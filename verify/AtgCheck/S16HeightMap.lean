import AtgCheck.S16Paths

/-! The finite contribution to joint size is unchanged by a field
extension. In particular, the fixed chart coefficients have a single
size bound as the approximating number field varies. -/
noncomputable section
namespace AtgCheck.Transfer.Height
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Filter Function
variable [Fintype I] [NumberField K₀] [NumberField K]

theorem sup {x : I → K} {v : Place K} {A : ℝ} (h : 1 ≤ A)
    (e : ∀ i, v.abv (x i) ≤ A) : maximum x v ≤ A := by
  obtain ⟨z,hz,eq⟩ := exists_max x v
  rw [←eq]
  rcases mem_insert.mp hz with rfl|p
  · rwa [map_one]
  obtain ⟨i,_,rfl⟩ := mem_image.mp p
  exact e i

theorem maximum_map (x : I → K₀) (τ : K₀ →+* K) (v : Place K) :
    maximum (τ ∘ x) v = maximum x (v.comap τ) := by
  apply le_antisymm
  · exact sup (one _ _) fun i => by simpa using at_place x (v.comap τ) i
  exact sup (one _ _) fun i => by simpa using at_place (τ ∘ x) v i

def part (x : I → K) : Place K → ℝ
  | .inf _ => 0
  | .fin v => bitsAt x (.fin v)

theorem part_finite (x : I → K) : HasFiniteSupport (part x) := by
  have e : ∀ᶠ v : Place K in cofinite, part x v = 0 :=
    Place.eventually_iff_fin.mpr ((ordinary x).mono fun _ h => h.1)
  exact eventually_cofinite.mp e

theorem account (x : I → K) :
    (∑ᶠ v : Place K, v.weight * part x v) = debt x := by
  rw [Place.finsum_split (show HasFiniteSupport (fun v : Place K => v.weight * part x v) from
    (part_finite x).mul_right Place.weight)]
  simp only [part,mul_zero,sum_const_zero,zero_add]
  apply finsum_eq_sum_of_support_subset
  intro v hv
  by_contra h
  exact hv (by simp [(outside x v h).1])

theorem debt_map (x : I → K₀) (τ : K₀ →+* K) : debt (τ ∘ x) = debt x := by
  have e (v : Place K) : part (τ ∘ x) v = part x (v.comap τ) := by
    cases v <;> simp only [part,Place.comap_inf,Place.comap_fin,bitsAt,maximum_map]
  rw [←account,←account x]
  simp_rw [e]
  exact Place.weighted_comap τ (part_finite x)

theorem size_map (x : I → K₀) (τ : K₀ →+* K) : size (τ ∘ x) ≤ size x := by
  rw [size,size,debt_map]
  apply add_le_add_left
  apply Finset.sup'_le
  intro w _
  rw [bitsAt,maximum_map,Place.comap_inf]
  exact to_infinity _ _

end AtgCheck.Transfer.Height
