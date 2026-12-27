import AtgCheck.ZigTensorInnerLoop
import AtgCheck.ZigTensorCombine
import AtgCheck.ZigTensorSupport

/-! Short-circuit mismatch, exact reads, and the order of arithmetic
failures in the inner-product method. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]
variable {σ : R → R}

def innerLoop : Code .item Acc :=
  .zip false "x" "y" (.values (.unary .tData d₁)) (.values (.unary .tData d₂))
    accumulate (.ret d₀)

theorem inner_track (p : ℕ) (f : Links K) (h : Heap K) (d e : Tensor) (x : K)
    (hd : d.data.len = n) (he : e.data.len = n) :
    (Source.values (.unary .tData d₁) : Source Acc .item).zip p h f (x,d,e,())
      (.values (.unary .tData d₂)) = .ok (pairTrack K d e n) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,Unary.eval,ok_bind,pure,Except.pure]
  exact Track.zip_eq (congrArg some hd) (congrArg some he)

theorem inner_run (fuel : ℕ) (law : InnerLaw allow rep f.ops σ)
    (hd : d.Model p rep h ds X) (he : e.Model p rep h ds Y) :
    let y := innerLoop.run p fuel f (f.ops.zero,d,e,()) h
    y.1 = h ∧ Family.Good allow rep y.2 (dot σ X Y ds.prod) := by
  have run := inner_loop p fuel law hd he
  simp only [innerLoop,Code.run,Code.exec,inner_track p f h d e f.ops.zero hd.valid.len he.valid.len]
  unfold innerVisit at run
  generalize Track.loop _ _ _ = y at run ⊢
  cases run with
  | next a =>
    obtain ⟨acc,rfl,good⟩ := a
    exact ⟨rfl,good⟩
  | again a _ => contradiction
  | halt a => exact a

def InnerCorrect (proc : Method Pair .item) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es
    (allow : Stop → Prop) (rep : K → R → Prop) (σ : R → R) (X Y : ℕ → R),
    InnerLaw allow rep f.ops σ → Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y →
    let y := proc.run p fuel (links p fuel f) (d,e,()) h
    y.1 = h ∧ if ds ≠ es then y.2 = .error (.err .invalidShape)
      else Family.Good allow rep y.2 (dot σ X Y ds.prod)

theorem inner_correct : InnerCorrect inner := by
  intro K R inst p fuel f h d e ds es allow rep σ X Y law hd he
  have src : inner.body =
      Code.guard false (.unary .not (.binary .sameShape d₀ d₁)) (.err .invalidShape)
        (.decl "acc" true false .zero innerLoop) := rfl
  have ne : (Term.unary .not (.binary .sameShape d₀ d₁) : Term Pair _).eval p h
      (links p fuel f) (d,e,()) = .ok (decide (ds ≠ es)) :=
    different fuel f hd.valid he.valid rfl rfl
  dsimp only
  simp only [Method.run,src,Code.run_guard_error,ne,invoke_ok,decide_eq_true_eq]
  by_cases hm : ds ≠ es
  · simp only [if_pos hm,and_self]
  simp only [if_neg hm,Code.run_decl,Term.eval,invoke_ok]
  obtain rfl := not_not.mp hm
  exact inner_run (f := links p fuel f) fuel law hd he

end Ten
end AtgCheck.Zig.Dense
