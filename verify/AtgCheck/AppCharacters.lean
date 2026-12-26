import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.Basic
import AtgCheck.AppProjection
import Mathlib.Algebra.Group.TypeTags.Basic

/-! Character extension for arbitrary finite abelian codes. Working over
an algebraically closed field makes the multiplicative group divisible.
Baer's criterion extends the character over the product alphabet. -/
noncomputable section
namespace AtgCheck.Abelian
open scoped Classical
open Finset

variable {C K I : Type} [Field K] [IsAlgClosed K] [AddCommGroup C]

@[instance_reducible] def divisible_units : DivisibleBy (Additive Kˣ) ℤ := by
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : K) (Nat.pos_of_ne_zero hn)
    have e : u ≠ 0 := by
      rintro rfl
      exact a.toMul.ne_zero (h.symm.trans (zero_pow hn))
    refine ⟨Additive.ofMul (Units.mk0 u e),Additive.toMul.injective ?_⟩
    rw [toMul_nsmul]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h))
  exact AddGroup.divisibleByIntOfDivisibleByNat _

variable {A : I → Type} [Fintype I] [∀ i, AddCommGroup (A i)]
  (f : ∀ i, C →+ A i)

theorem character (sep : Separates f) (χ : C → K) (z : χ 0 = 1)
    (add : ∀ a b, χ (a + b) = χ a * χ b) :
    ∃ g : ∀ i, A i → K, ∀ c, (∏ i, g i (f i c)) = χ c := by
  let : DivisibleBy (Additive Kˣ) ℤ := divisible_units
  let : Module.Injective ℤ (Additive Kˣ) := (Module.Baer.of_divisible _).injective
  have live (a : C) : χ a ≠ 0 := by
    intro h
    have e := add a (-a)
    rw [add_neg_cancel,z,h,zero_mul] at e
    exact one_ne_zero e
  let ϕ : C →+ Additive Kˣ :=
    { toFun c := Additive.ofMul (Units.mk0 _ (live c))
      map_zero' := Additive.toMul.injective (Units.ext z)
      map_add' a b := Additive.toMul.injective (Units.ext (add a b)) }
  let j : C →+ (∀ i, A i) :=
    { toFun c i := f i c
      map_zero' := funext fun _ => map_zero _
      map_add' a b := funext fun _ => map_add _ a b }
  obtain ⟨h,e⟩ := Module.Injective.out j.toIntLinearMap sep ϕ.toIntLinearMap
  refine ⟨fun i a => (h (Pi.single i a)).toMul, ?_⟩
  intro c
  have u : h (∑ i, Pi.single i (j c i)) = ϕ c := by rw [univ_sum_single]; exact e c
  rw [map_sum] at u
  have k := congrArg Additive.toMul u
  rw [toMul_sum] at k
  have q := congrArg (Units.coeHom K) k
  rw [map_prod] at q
  exact q

end AtgCheck.Abelian
