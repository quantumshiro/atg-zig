import OAI.NumberTheory.Transcendence.TensorRate.Copy.CostReduction

/-! Positive Kraft weights for the three possible tile summands.
The limiting distribution may assign mass zero to a summand. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

abbrev Letter := Fin 3

def weights (a b : ℝ) : Letter → ℝ := ![1-a-b,a,b]

lemma tangent {x : ℝ} (hx : 0 ≤ x) :
    entr x ≤ x * Real.logb 2 3 + (1/3 - x) / Real.log 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hx.eq_or_lt with eq|pos
  · subst x
    simp only [entr,neg_zero,zero_mul,sub_zero,zero_add]
    positivity
  have bound := Real.log_le_sub_one_of_pos (by positivity : 0 < (3*x)⁻¹)
  rw [Real.log_inv,Real.log_mul (by norm_num) pos.ne'] at bound
  have prod := mul_le_mul_of_nonneg_left bound pos.le
  rw [mul_sub,mul_inv_rev,mul_left_comm,inv_mul_cancel_left₀ pos.ne',← one_div] at prod
  unfold entr Real.logb
  field_simp
  linarith only [prod]

lemma entropy_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    entropy a b ≤ Real.logb 2 3 := by
  have hz : 0 ≤ 1-a-b := by linarith
  unfold entropy
  have h := add_le_add (add_le_add (tangent hz) (tangent ha)) (tangent hb)
  exact h.trans_eq (by ring)

lemma lengths (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ 1-a-b)
    {e : ℝ} (he : 0 < e) :
    ∃ l : Letter → ℝ, GradedSum.Kraft l ∧
      (1-a-b)*l 0 + a*l 1 + b*l 2 ≤ entropy a b + e := by
  let z := (2:ℝ)^e
  let δ := (z-1)/3
  have z1 : 1 < z := Real.one_lt_rpow (by norm_num) he
  have zp : 0 < z := zero_lt_one.trans z1
  have dp : 0 < δ := by unfold δ; linarith
  let cost (x : ℝ) := -Real.logb 2 ((x+δ)/z)
  have term (x : ℝ) (hx : 0 ≤ x) : (2:ℝ)^(-cost x) = (x+δ)/z := by
    rw [show -cost x = _ from neg_neg _,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have upper (x : ℝ) (hx : 0 ≤ x) : x * cost x ≤ entr x + x*e := by
    rcases hx.eq_or_lt with eq|pos
    · simp [← eq,entr]
    have less := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) pos (le_add_of_nonneg_right dp.le)
    unfold cost entr
    rw [Real.logb_div (by positivity) zp.ne',show Real.logb 2 z = e from
      Real.logb_rpow (by norm_num) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left less hx]
  refine ⟨fun i => cost (weights a b i),?_,?_⟩
  · change ∑ i : Fin 3, _ ≤ _
    rw [Fin.sum_univ_three]
    change 2^(-cost (1-a-b)) + 2^(-cost a) + 2^(-cost b) ≤ (1:ℝ)
    rw [term _ hs,term _ ha,term _ hb,← add_div,← add_div,div_le_iff₀ zp]
    unfold δ
    linarith
  change (1-a-b)*cost (1-a-b) + a*cost a + b*cost b ≤ _
  unfold entropy
  linarith only [upper _ ha,upper _ hb,upper _ hs]

end AtgCheck.Barrier
