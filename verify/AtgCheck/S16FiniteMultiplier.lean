import AtgCheck.S16Multiplier

/-! The finite prime version of the trace multiplier. Integral
powers of p lose less than log₂ p bits, irrespective of ramification. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

namespace Multiplier
variable {x : I → K} {t q : ℕ} {U A H ρ : ℝ}


variable {p : ℕ}

def gain (s : Finset (FinPlace K)) := ∑ v ∈ s, (Place.fin v).weight

theorem rounded (hp : p.Prime) (hu : 0 ≤ U) :
    ∃ c : ℝ, U - Real.logb 2 p ≤ c ∧ c ≤ U ∧
      ∀ v : FinPlace K, v.resPrime.val = p → ∃ z : K, v.abv z = (2:ℝ)^c := by
  let d := Real.logb 2 p
  have pos : 0 < d := Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)
  let n := ⌊U/d⌋₊
  have lo : n*d ≤ U := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hu pos.le))
  have hi : U < ((n:ℝ)+1)*d := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨n*d,by unfold d at *; linarith,lo,?_⟩
  intro v hv
  refine ⟨((p:K)⁻¹)^n,?_⟩
  have eq : v.abv (p:K) = (p:ℝ)⁻¹ := PPlace.abv_p (K:=K) ⟨v,hv⟩
  rw [map_pow,map_inv₀,eq,inv_inv,mul_comm,Real.rpow_mul_natCast (by norm_num)]
  unfold d
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hp.pos : 0 < (p:ℝ))]

lemma base_le (v : FinPlace K) : Height.radius x t q v ≤ 0 := by
  have e : v.abv 2 ≤ 1 := by simpa using v.isNonarchimedean.apply_intCast_le_one (n:=2)
  have l : Real.logb 2 (v.abv 2) ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (v.abv.pos (by norm_num : (2:K) ≠ 0)) e
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) l).trans
    (mul_nonneg (Nat.cast_nonneg _) (Height.nonneg ..)))

theorem finite (ι : InfinitePlace K) (s : Finset (FinPlace K))
    (hp : p.Prime) (over : ∀ v ∈ s, v.resPrime.val = p)
    (hu : 0 ≤ U)
    (h : threshold K ≤ gain s * (U - Real.logb 2 p) - A - q - t * Height.debt x) :
    ∃ ξ : K, (∀ σ : K →+* ℂ, ‖σ ξ - σ (focus ι (InfinitePlace.mk σ))‖ ≤
        (2:ℝ)^(-A)) ∧
      (∀ v ∈ s, v.abv ξ ≤ (2:ℝ)^U) ∧
      (∀ v : FinPlace K, v ∉ s → v.abv ξ ≤ (2:ℝ)^Height.radius x t q v) := by
  obtain ⟨c,hc,le,attained⟩ := rounded (K:=K) hp hu
  let a (w : InfinitePlace K) := algebraMap K (Infinity w) (focus ι w)
  let b (v : FinPlace K) := if v ∈ s then c else Height.radius x t q v
  have bound : threshold K ≤ (∑ w : InfinitePlace K, (Place.inf w).weight * (-A)) +
      ∑ v ∈ Height.support x ∪ s, (Place.fin v).weight * b v := by
    have le (v : FinPlace K) :
        (Place.fin v).weight * Height.radius x t q v +
        (if v ∈ s then (Place.fin v).weight * (U-Real.logb 2 p) else 0) ≤
        (Place.fin v).weight * b v := by
      unfold b
      split
      · rw [←mul_add]
        exact mul_le_mul_of_nonneg_left ((add_le_of_nonpos_left (base_le v)).trans hc)
          (Place.weight_pos _).le
      rw [add_zero]
    have e := sum_le_sum (s:=Height.support x ∪ s) (fun v _ => le v)
    rw [sum_add_distrib,Height.charge x t q subset_union_left,sum_ite,
      filter_mem_eq_inter,inter_eq_right.mpr subset_union_right,sum_const_zero,add_zero,←sum_mul] at e
    rw [←sum_mul,Place.sum_weight_inf]
    unfold gain at h
    linarith
  have value (v : FinPlace K) : ∃ z : K, v.abv z = (2:ℝ)^b v := by
    unfold b
    split
    · rename_i hv;exact attained v (over _ hv)
    exact Height.realized x t q _
  obtain ⟨ξ,r,u⟩ := covering (Height.support x ∪ s) (fun _ => -A) b a (fun _ => 0)
    value (fun v hv => by
      rw [mem_union,not_or] at hv
      exact ⟨rfl,by simp [b,hv.2,Height.standard x t q _ hv.1]⟩) bound
  have ab (v) : v.abv ξ ≤ (2:ℝ)^b v := by simpa [Local,Place.norm_algebraMap] using u v
  exact ⟨ξ,fun σ => arch_local _ σ _ (r _),
    fun v hv => (ab v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa [b,hv] using le)),fun v hv => by simpa [b,hv] using ab v⟩

end Multiplier
end AtgCheck.Transfer
