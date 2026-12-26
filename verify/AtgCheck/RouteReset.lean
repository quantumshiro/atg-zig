import AtgCheck.RouteRead

/-! Removing a translation at counter zero. Only the first digit
and the high bin of the second are consulted. A bin straddling a
threshold uses its lower endpoint and is included in the repair. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {D : Radix} (a x y : D.Label) (z w : Fin D.u) (l k : ℤ)

def unshifted (D : Radix) : D.Label := (⟨0,D.hu⟩,⟨0,D.hv⟩)

@[simp] lemma shifted_zero : shifted D.unshifted x = x.1 := plus_zero _ _

@[simp] lemma translation_zero : translation D.unshifted x = x := by
  apply Prod.ext
  · exact shifted_zero _
  simp only [translation,second,shifted_zero]
  apply eq
  have k : change D.unshifted x.1 = 0 := by
    have := (range x.1).1
    simp only [change,carry,show integer D.unshifted.1 = 0 from rfl,
      show integer D.unshifted.2 = 0 from rfl,if_neg (not_lt.mpr this),zero_add]
  simp only [plus,val_digit,k,add_zero,if_pos (range x.2).2]

@[simp] lemma at_reset : encode a 0 x = (shifted a x,x.2) := by
  simp [encode]

@[simp] lemma reset_out : encode D.unshifted 0 x = x := by simp

def high (k : Fin D.v) : Fin D.h := (finProdFinEquiv.symm k).1
def low (k : Fin D.v) : Fin D.w := (finProdFinEquiv.symm k).2
def base (b : Fin D.h) := integer b * D.w

def detour := (x.1, high x.2)
def chord := low x.2

def distribute (D : Radix) : D.Label ≃ (Fin D.u × Fin D.h) × Fin D.w :=
  (Equiv.prodCongr (Equiv.refl (Fin D.u)) (finProdFinEquiv (m:=D.h) (n:=D.w)).symm).trans
    (Equiv.prodAssoc _ _ _).symm

lemma distributed : D.distribute x = (detour x,chord x) := rfl

lemma split_second (k : Fin D.v) : integer k = base (high k) + integer (low k) := by
  have back := (finProdFinEquiv (m:=D.h) (n:=D.w)).apply_symm_apply k
  have e := congrArg integer back
  change integer (finProdFinEquiv (high k,low k)) = integer k at e
  rw [← e]
  unfold integer base
  change ((↑((low k).val + D.w * (high k).val)) : ℤ) = _
  push_cast
  unfold integer
  ring

lemma full_second {x y : Fin D.v} (a : high x = high y) (b : low x = low y) :
    x = y := finProdFinEquiv.symm.injective (Prod.ext a b)

lemma bin_range (k : Fin D.v) :
    base (high k) ≤ integer k ∧ integer k < base (high k) + D.w := by
  have h := range (low k)
  have e := split_second k
  omega

def threshold (a : D.Label) (z : Fin D.u) := (D.v:ℤ) - change a z
def ambiguous :=
  base (high x.2) < threshold a (shifted a x) ∧
    threshold a (shifted a x) < base (high x.2) + D.w

def resetChange (a : D.Label) (z : Fin D.u) (b : Fin D.h) :=
  change a z - (if base b < threshold a z then 0 else (D.v:ℤ))

def weight (a : D.Label) (p : Fin D.u × Fin D.h) :=
  -2 * resetChange a p.1 p.2 * integer p.1

def restored (a : D.Label) (p : Fin D.u × Fin D.h) :=
  (minus p.1 (integer a.1) ⟨(range _).1,(range _).2.le⟩,p.2)

/-- Physical reset, with explicit preservation of the untouched low digit. -/
def reset (a : D.Label) (p : D.Label) : D.Label := ((restored a (detour p)).1,p.2)

theorem reset_correct : reset a (encode a 0 x) = x := by
  rw [at_reset]
  exact Prod.ext (minus_plus x.1 (integer a.1) ⟨(range _).1,(range _).2.le⟩) rfl

theorem reset_matches (good : ¬ ambiguous a x) :
    resetChange a (shifted a x) (high x.2) =
      integer (translation a x).2 - integer x.2 := by
  rw [second_difference,resetChange]
  have bounds := bin_range x.2
  unfold ambiguous threshold at *
  split_ifs <;> omega

theorem reset_exponent (good : ¬ ambiguous a x) :
    weight a (detour (encode a 0 x)) + gamma D.unshifted 0 x - gamma a 0 x = 0 := by
  simp only [weight,detour,at_reset,gamma,shifted_zero,translation_zero,reset_matches a x good]
  ring

end AtgCheck.Route.Radix
