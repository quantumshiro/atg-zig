import AtgCheck.ZigTensorProductWork
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Shared size arithmetic for paired tensor products and direct
sums. Every local size is bounded by the total positive volume.
A failure at a local dimension therefore certifies a size overflow
even if the complete shape was never practical to allocate. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}

def localSize (op : Checked) (x y : ℕ) : ℕ :=
  match op with
  | .add => x+y
  | .mul => x*y

def joined (op : Checked) (ds es : List ℕ) := List.zipWith (localSize op) ds es

variable {op : Checked}

theorem joined_len (op : Checked) (same : ds.length = es.length) :
    (joined op ds es).length = ds.length := by simp [joined,same]

theorem joined_get (op : Checked) (same : ds.length = es.length) (hi : i < ds.length) :
    (joined op ds es)[i]'(hi.trans_eq (joined_len op same).symm) =
      localSize op ds[i] (es[i]'(hi.trans_eq same)) := by
  simp [joined]

theorem joined_positive (op : Checked) (hd : 0 < ds.prod) (he : 0 < es.prod)
    (same : ds.length = es.length) : 0 < (joined op ds es).prod := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => exact Nat.one_pos
    | cons => simp at same
  | cons d ds ih =>
    cases es with
    | nil => simp at same
    | cons e es =>
      rw [List.prod_cons] at hd he
      refine Nat.mul_pos (n := localSize op d e) ?_
        (ih (Nat.pos_of_mul_pos_left hd) (Nat.pos_of_mul_pos_left he) (Nat.succ.inj same))
      have a := Nat.pos_of_mul_pos_right hd
      have b := Nat.pos_of_mul_pos_right he
      cases op with
      | mul => exact Nat.mul_pos a b
      | add => exact Nat.add_pos_left a _

theorem site_le (hd : 0 < ds.prod) (hi : i < ds.length) : ds[i] ≤ ds.prod :=
  Nat.le_of_dvd hd (List.dvd_prod (List.getElem_mem hi))

theorem joined_failure (same : ds.length = es.length)
    (volume : 0 < (joined op ds es).prod) (hi : i < ds.length)
    (bad : ¬ Fits p (localSize op ds[i] (es[i]'(hi.trans_eq same)))) :
    ¬ Fits p (joined op ds es).prod := by
  intro good
  exact bad (by rw [← joined_get op same hi]
                exact lt_of_le_of_lt (site_le volume _) good)

def WordPrefix (g : Heap K) (v : Span) (ds : List ℕ) (i : ℕ) :=
  ∀ j, j < i → ∀ hj : j < ds.length, g.words v.id (v.start+j) = some ds[j]

theorem WordPrefix.next (a : WordPrefix g v ds i) (hi : i < ds.length) :
    WordPrefix (g.putWord v i ds[i]) v ds (i+1) := by
  intro j hj hj'
  by_cases e : j = i
  · subst j
    exact if_pos ⟨rfl,rfl⟩
  exact (if_neg (fun h => e (Nat.add_left_cancel h.2))).trans (a j (by omega) hj')

def Formed (h : Heap K) (a : ℕ) (vs : List Span) (v : Span) (ds : List ℕ)
    (i : ℕ) (g : Heap K) :=
  h.Scratch g a vs ∧ WordPrefix g v ds i

def Oversize (p : ℕ) (h : Heap K) (a : ℕ) (vs : List Span) (ds : List ℕ)
    (g : Heap K) (e : Stop) :=
  h.Scratch g a vs ∧ e = .err .overflow ∧ ¬ Fits p ds.prod

def dimensionTrack (K : Type) (v a b : Span) (n : ℕ) : Track K (Address × ℕ × ℕ) :=
  (Track.addresses v).pair ((Track.indices a).pair (Track.indices b) (some n)) (some n)

theorem dimension_store (p fuel : ℕ) (f : Links K) (op : Checked) (s : Stack K Γ)
    (g : Heap K) (v : Span) (i x y : ℕ) :
    let t := (Address.mk v i,x,y,s)
    (makeDimension op Γ).exec p fuel f (t,g) =
      Run.expect (t,g) (check p .ptr (localSize op x y) (.err .overflow)) fun z =>
        Control.accept t (g.storeWord v i z) (fun _ => Run.pure) := by
  simp only [makeDimension,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,Binary.eval,
    Checked.eval,localSize]
  cases op <;> simp only [check] <;> split <;> rfl

end Ten
end AtgCheck.Zig.Dense
