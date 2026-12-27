import AtgCheck.SourceNetwork
import AtgCheck.RegularDegree

noncomputable section
namespace AtgCheck.Source
open Tasks Tasks.Replicas Repack Finset
open scoped Classical
local instance : Zero Bool := ⟨false⟩

namespace Expansion
variable {V W X J : Type} {g l : ℕ} [Fintype V] [Fintype W] [Fintype J]
  {b : Block V (X ⊕ W) g l} {p : Pad W J}
  (d : Expansion b p) (x : X → Whole g l → Bool)

def eqs (y : J → Whole g l → Bool) (j : J) :=
  ∏ z, if y j z = y (d.relay.parent j) z then (1:ℤ) else 0

def emitted (y : J → Whole g l → Bool) :=
  d.assembled x y * ∏ j, d.eqs y j

omit [Fintype W] in
theorem actual (all : ∀ j, (p.origin j).isSome) (y : J → Whole g l → Bool) :
    d.emitted x y = d.path x y := by
  have h (j : J) : d.eqs y j = if d.relay.checks y j then 1 else 0 := by
    obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp (all j)
    simp only [eqs,Fintype.prod_ite_zero,prod_const_one,←funext_iff,Relay.checks,e]
  simp only [emitted,h,Fintype.prod_ite_zero,prod_const_one,mul_ite,mul_one,mul_zero]
  by_cases e : ∀ j, d.relay.checks y j
  · rw [path, if_pos (show d.relay.linked y from e), if_pos e]
  rw [path, if_neg (show ¬d.relay.linked y from e), if_neg e]

theorem compiled (all : ∀ j, (p.origin j).isSome) :
    (∑ y, d.emitted x y) = (∑ a, full b.table b.wire b.shift (Sum.elim x a)) ∧
    (∑ y, |d.emitted x y|) = ∑ a, |full b.table b.wire b.shift (Sum.elim x a)| := by
  simp only [d.actual x all]
  exact d.values x

end Expansion
end AtgCheck.Source
