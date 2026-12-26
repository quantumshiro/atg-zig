import AtgCheck.AppScoredRadiusError

/-! Gaussian direction and expected displacement between the exact
draw and its finite approximation. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


lemma gaussian_second (v : E) :
    (∫ x, ⟪v,x⟫^2 ∂stdGaussian E) = ‖v‖^2 := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v
  have m : MemLp L 2 (stdGaussian E) := IsGaussian.memLp_two_id.continuousLinearMap_comp L
  have h := variance_dual_stdGaussian L
  have e : ‖L‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  rw [variance_eq_sub m,integral_strongDual_stdGaussian,e] at h
  simp only [Pi.pow_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at h
  exact h

lemma gaussian_energy : (∫ x, ‖x‖^2 ∂stdGaussian E) = (Module.finrank ℝ E:ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have h (i) : Integrable (fun x => ⟪b i,x⟫ ^ 2) (stdGaussian E) := by
    apply Integrable.of_integral_ne_zero
    rw [gaussian_second,b.orthonormal.1 i]
    norm_num
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => h i)]
  simp [gaussian_second,b.orthonormal.1]

lemma gaussian_norm : (∫ x, ‖x‖ ∂stdGaussian E) ≤ Real.sqrt (Module.finrank ℝ E) := by
  have h := mean_le_root (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  simpa [gaussian_energy] using h

def sample (m : ℕ) (w : Ω × E) := approx m w.1 • w.2

abbrev joint (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] := iid.prod (stdGaussian E)

lemma sample_int (m : ℕ) : Integrable (sample m) (joint E) :=
  (approx_int m).smul_prod IsGaussian.integrable_id

lemma draw_int : Integrable draw (joint E) := radial_int.smul_prod IsGaussian.integrable_id

def distanceBound (d m : ℕ) := Real.sqrt (Real.pi * d / (6 * (m:ℝ)^3))

theorem displacement {m : ℕ} (hm : 0 < m) :
    (∫ w, ‖draw w - sample m w‖ ∂joint E) ≤ distanceBound (Module.finrank ℝ E) m := by
  have f (w : Ω × E) : ‖draw w - sample m w‖ = |radial w.1 - approx m w.1| * ‖w.2‖ := by
    rw [draw,sample,← sub_smul,norm_smul,Real.norm_eq_abs]
  simp_rw [f]
  rw [joint,integral_prod_mul (fun x => |radial x - approx m x|) norm]
  refine (mul_le_mul (radius_error hm) gaussian_norm
    (integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [distanceBound,← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]

end AtgCheck.Scored.Mixture
