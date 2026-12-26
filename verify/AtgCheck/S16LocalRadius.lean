import AtgCheck.S16Height

/-! Ball radii of the modulus 2^q times a power of the joint
denominator ideal. The product formula charges exactly q bits. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

namespace Height

variable (x : I → K) (t q : ℕ)

def radius (v : FinPlace K) := q * Real.logb 2 (v.abv 2) - t * bitsAt x (.fin v)

theorem modulus (v : FinPlace K) :
    (2:ℝ)^radius x t q v = v.abv (2^q) / maximum x (.fin v)^t := by
  have pos := v.abv.pos (by norm_num : (2:K) ≠ 0)
  rw [radius,Real.rpow_sub (by norm_num),mul_comm (q:ℝ),mul_comm (t:ℝ),
    Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),exp,
    Real.rpow_logb (by norm_num) (by norm_num) pos,map_pow]

theorem realized (v : FinPlace K) : ∃ z : K, v.abv z = (2:ℝ)^radius x t q v := by
  obtain ⟨z,_,h⟩ := exists_max x (.fin v)
  rw [Place.abv_fin] at h
  exact ⟨2^q/z^t,by rw [modulus,map_div₀,map_pow,map_pow,h]⟩

theorem standard (v : FinPlace K) (hv : v ∉ support x) : radius x t q v = 0 := by
  obtain ⟨a,b⟩ := outside x v hv
  simp [radius,a,b]

theorem at_two {S : Finset (FinPlace K)} (outside : ∀ v ∉ S, v.abv 2 = 1) :
    ∑ v ∈ S, (Place.fin v).weight * Real.logb 2 (v.abv 2) = -1 := by
  let f (v : Place K) := v.weight * Real.log (v.abv 2)
  have h : Function.HasFiniteSupport f := (Place.hasFiniteSupport_log (2:K)).mul_right _
  have e : ∑ᶠ v, f v = 0 := Place.product_formula _
  have ht (w : InfinitePlace K) : w (2:K) = 2 := by
    rw [←InfinitePlace.norm_embedding_eq,map_ofNat,Complex.norm_ofNat]
  have two (w : InfinitePlace K) : (Place.inf w).abv 2 = 2 := ht w
  have sub : Function.support (fun v : FinPlace K => f (.fin v)) ⊆ S := by
    intro v hv
    by_contra hn
    exact hv (by simp [f,outside v hn])
  rw [Place.finsum_split h,finsum_eq_sum_of_support_subset _ sub] at e
  simp only [f,Place.abv_fin,two,←Finset.sum_mul,Place.sum_weight_inf,one_mul] at e
  simp only [Real.logb,←mul_div_assoc,←Finset.sum_div]
  rw [div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  linarith

theorem charge {S : Finset (FinPlace K)} (hs : support x ⊆ S) :
    (∑ v ∈ S, (Place.fin v).weight * radius x t q v) = - (q:ℝ) - t*debt x := by
  have scale (v : FinPlace K) : (Place.fin v).weight * radius x t q v =
      q*((Place.fin v).weight * Real.logb 2 (v.abv 2)) -
      t*((Place.fin v).weight * bitsAt x (.fin v)) := by unfold radius;ring
  have out : ∀ v ∉ S, v.abv 2 = 1 := fun v hv => (outside x v (mt (@hs v) hv)).2
  simp_rw [scale,sum_sub_distrib,←Finset.mul_sum,at_two out,←debt_sum x hs]
  ring

theorem scaled {z : K} (v : FinPlace K) (hz : v.abv z ≤ (2:ℝ)^radius x t q v)
    {u : K} (hu : v.abv u ≤ maximum x (.fin v)^t) :
    v.abv (z*u) ≤ v.abv (2^q) := by
  rw [map_mul]
  apply (mul_le_mul hz hu (v.abv.nonneg _) (by positivity)).trans
  rw [modulus,div_mul_cancel₀ _ (pow_ne_zero _ (pos ..).ne')]

end Height
end AtgCheck.Transfer
