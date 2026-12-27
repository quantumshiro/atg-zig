import AtgCheck.TagRouteBox

/-! The normalized Euclidean norm and its constants. The normalization by n stays the same when signed demands are added. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

variable [Fintype I] {x y z : I → ℝ}

def normN (n : ℕ) (x : I → ℝ) := √(innerN n x x)

lemma norm_nn (n : ℕ) (x : I → ℝ) : 0 ≤ normN n x := Real.sqrt_nonneg _

lemma inner_sq (n : ℕ) (x : I → ℝ) : innerN n x x = (∑ i, (x i)^2)/n := by
  simp only [innerN,sq]

lemma norm_sq (n : ℕ) (x : I → ℝ) : normN n x ^2 = innerN n x x := by
  unfold normN
  rw [inner_sq,Real.sq_sqrt (by positivity)]

lemma inner_le (n : ℕ) (x y : I → ℝ) :
    |innerN n x y| ≤ normN n x * normN n y := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nn ..) (norm_nn ..))
  rw [sq_abs,mul_pow,norm_sq,norm_sq,inner_sq,inner_sq,innerN,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (by positivity)

lemma add_inner (n : ℕ) (x y z : I → ℝ) :
    innerN n (x+y) z = innerN n x z + innerN n y z := by
  simp only [innerN,Pi.add_apply,add_mul,sum_add_distrib,add_div]

lemma sub_inner (n : ℕ) (x y z : I → ℝ) :
    innerN n (x-y) z = innerN n x z - innerN n y z := by
  simp only [innerN,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

lemma scale_inner (n : ℕ) (a : ℝ) (x y : I → ℝ) :
    innerN n (a • x) y = a*innerN n x y := by
  simp only [innerN,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_div_assoc]

lemma swap_inner (n : ℕ) (x y : I → ℝ) : innerN n x y = innerN n y x := by
  simp only [innerN,mul_comm]

lemma norm_sub (n : ℕ) (x y : I → ℝ) : normN n (x-y) ≤ normN n x + normN n y := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nn ..) (norm_nn ..))
  rw [norm_sq,sub_inner,swap_inner _ x,swap_inner _ y (x-y),sub_inner,sub_inner,
    swap_inner _ y x,add_sq,norm_sq,norm_sq]
  linarith [(abs_le.mp (inner_le n x y)).1]

lemma norm_scale (n : ℕ) (a : ℝ) (x : I → ℝ) : normN n (a • x) = |a| * normN n x := by
  apply (sq_eq_sq₀ (norm_nn ..) (mul_nonneg (abs_nonneg _) (norm_nn ..))).mp
  rw [norm_sq,mul_pow,sq_abs,norm_sq,scale_inner,swap_inner _ x,scale_inner,sq,mul_assoc]

lemma norm_sub_rev (n : ℕ) (x y : I → ℝ) : normN n (x-y) = normN n (y-x) := by
  unfold normN
  rw [inner_sq,inner_sq]
  simp only [Pi.sub_apply,sub_sq_comm]

lemma norm_bounded (n : ℕ) (m : ∀ i, |x i| ≤ a) :
    normN n x ≤ √((Fintype.card I:ℝ)*a^2/n) := by
  rw [normN,inner_sq]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
  simpa using sum_le_card_nsmul univ (fun i => x i^2) (a^2) (fun i _ =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (m i) 2))

end AtgCheck.TagRoute
