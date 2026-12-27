import AtgCheck.ZigTensorEquality
import Mathlib.Data.Finset.Card

/-! The support counter computes a cardinality, with every partial
sum bounded by the number of visited entries. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]
open scoped Classical

noncomputable def count (X : ℕ → R) (n : ℕ) :=
  ((Finset.range n).filter (fun i => X i ≠ 0)).card

theorem count_zero (X : ℕ → R) : count X 0 = 0 := by simp [count]

theorem count_le (X : ℕ → R) (n : ℕ) : count X n ≤ n :=
  le_trans (Finset.card_filter_le ..) (Finset.card_range n).le

theorem count_succ (X : ℕ → R) (n : ℕ) :
    count X (n+1) = count X n + if X n = 0 then 0 else 1 := by
  rw [count,count,Finset.range_add_one,Finset.filter_insert]
  by_cases eq : X n = 0 <;> simp [eq]

def visit (p fuel : ℕ) (f : Links K) (x : K) : Action (State K Count) ℕ :=
  Control.push x (updateCount.exec p fuel f)

theorem visit_run (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (h : Heap K) (d : Tensor) (hx : rep x (X i)) (hi : Fits p (i+1)) :
    visit p fuel f x ((count X i,d,()),h) = Run.pure ((count X (i+1),d,()),h) := by
  obtain ⟨b,hb,eq⟩ := law.eql hx law.zero
  have n : count X i + (if !b then 1 else 0) = count X (i+1) := by
    rw [count_succ,← eq]
    cases b <;> simp
  have step : Bin.add.eval p .ptr (count X i) (if !b then 1 else 0) = .ok (count X (i+1)) := by
    rw [Bin.eval,n]
    exact if_pos (show Fits p (count X (i+1)) from lt_of_le_of_lt (count_le _ _) hi)
  simp only [visit,Control.push,updateCount,Code.exec,Term.eval,Slot.get,ok_bind,Binary.eval,
    Unary.eval,hb,Run.expect_ok,step]
  rfl

def supportLoop : Code .word Count :=
  .each false "x" (.values (.unary .tData d₁)) updateCount (.ret d₀)

theorem support_run (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (hd : d.Model p rep h ds X) :
    supportLoop.run p fuel f (0,d,()) h = (h,.ok (count X ds.prod)) := by
  let inv := fun i (z : State K Count) => z = ((count X i,d,()),h)
  let src : Track K K := Track.values d.data
  have run : Progress false (inv d.data.len) (fun _ _ => False)
      (Track.loop (.ok src) (visit p fuel f) ((0,d,()),h)) := by
    apply Track.loop_invariant rfl (show inv 0 _ by simp [inv,count_zero])
    rintro i hi z (rfl : z = _)
    obtain ⟨x,hx,r⟩ := hd.entries i hi
    refine ⟨x,hx,?_⟩
    rw [visit_run fuel law h d r (lt_of_le_of_lt hi hd.valid.width)]
    exact .next rfl
  obtain ⟨z,hz,(rfl : z = _)⟩ := run.total
  rw [supportLoop,Code.run,Code.exec]
  change output (Γ := Count) (r := .word)
    (Run.bind (Track.loop (.ok src) (visit p fuel f) ((0,d,()),h)) _) = _
  rw [hz,hd.valid.len]
  rfl

def SupportSizeCorrect (proc : Method Single .word) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d ds
    (allow : Stop → Prop) (rep : K → R → Prop) (X : ℕ → R),
    Family.ExactOps p allow rep f.ops → Tensor.Model p rep h d ds X →
    proc.run p fuel f (d,()) h = (h,.ok (count X ds.prod)) ∧ count X ds.prod ≤ ds.prod

theorem supportSize_correct : SupportSizeCorrect supportSize := by
  intro K R inst p fuel f h d ds allow rep X law hd
  refine ⟨?_,count_le ..⟩
  rw [supportSize,Method.run,Code.run_decl,Term.eval,check_zero,invoke_ok]
  exact support_run fuel law hd

end Ten
end AtgCheck.Zig.Dense
