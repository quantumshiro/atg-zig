import AtgCheck.S16PrimeFinite

/-! The number of selected prime ideals is at most the degree of
the field. In particular, choosing several places does not invalidate
the uniform bound on the number of terms in the expansion. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Prime
variable {R J : Type} [NormedField R] [IsUltrametricDist R]
variable {p : ℕ} {v : FinPlace K} {s : Finset (FinPlace K)}

open Function

lemma mass_le_one (hp : p.Prime) (over : ∀ v ∈ s, v.resPrime.val = p) :
    Multiplier.gain s ≤ 1 := by
  let b := some (⟨p,hp⟩ : Nat.Primes)
  let f := fun w : Place K => if w.base = b then w.weight else 0
  have hf : HasFiniteSupport f :=
    (Place.finite_base K b).subset fun w hw => of_not_not fun h => hw (if_neg h)
  have pos (w : Place K) : 0 ≤ f w := by
    unfold f
    split
    · exact w.weight_pos.le
    exact le_rfl
  have e : (∑ᶠ w, f w) = 1 := by
    refine Eq.trans (finsum_congr (fun w => ?_)) (Place.sum_weight_base K b)
    unfold f; split_ifs <;> rfl
  let t := s.image Place.fin
  rw [finsum_eq_sum_of_support_subset _ (show support f ⊆ (↑(t ∪ hf.toFinset) : Set _) by
      intro w hw;exact mem_union.mpr (.inr (hf.mem_toFinset.mpr hw)))] at e
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁:=t))
    (fun w _ _ => pos w)).trans_eq e)
  unfold t
  rw [sum_image (fun _ _ _ _ e => Place.fin.inj e)]
  exact le_of_eq (sum_congr rfl fun v hv => by
    have eq : v.resPrime = ⟨p,hp⟩ := Subtype.ext (over v hv)
    exact (if_pos (show (Place.fin v).base = b by rw [Place.base_fin,eq];rfl)).symm)

theorem count_le (hp : p.Prime) (over : ∀ v ∈ s, v.resPrime.val = p) :
    s.card ≤ finrank ℚ K := by
  have e := sum_le_sum (s:=s) (fun w _ => Place.inv_finrank_le_weight (Place.fin w))
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv] at e
  have pos : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one pos).mp (e.trans (mass_le_one hp over))

end Prime
end AtgCheck.Transfer
