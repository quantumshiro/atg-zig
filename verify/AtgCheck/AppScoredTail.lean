import AtgCheck.AppScoredMoments

/-! Variance of the omitted terms. The exact finite sum is bounded
by telescoping a cubic reciprocal. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def window (m n : ℕ) : Ω → ℝ := ∑ j ∈ Ico m n, term j
def fluctuation (m n : ℕ) (x : Ω) := window m n x - ∫ y, window m n y ∂iid

variable {m n : ℕ}

lemma window_mem (m n : ℕ) : MemLp (window m n) 2 iid := by
  rw [show window m n = fun x => ∑ j ∈ Ico m n, term j x from funext fun x => Finset.sum_apply x _ _]
  exact memLp_finsetSum _ fun j _ => term_mem j

lemma window_mean (m n : ℕ) :
    (∫ x, window m n x ∂iid) = ∑ j ∈ Ico m n, 1 / ((j:ℝ)+1)^2 := by
  simp only [window,Finset.sum_apply,integral_finsetSum _ (fun j _ => term_int j),term_mean]

lemma fluctuation_mem (m n : ℕ) : MemLp (fluctuation m n) 2 iid :=
  (window_mem m n).sub (memLp_const _)

lemma fluctuation_indep (hm : 0 < m) (n : ℕ) :
    IndepFun (fun x => |fluctuation m n x|) early iid := by
  have h : IndepFun (window m n) (term 0) iid :=
    term_independent.indepFun_finsetSum_of_notMem term_meas (by simp [hm.not_ge])
  have e : term 0 = fun x : Ω => x 0 := by funext x; simp [term]
  rw [e] at h
  exact h.comp (φ := fun a => |a - ∫ x, window m n x ∂iid|) (ψ := fun y => (Real.sqrt y)⁻¹)
    (by fun_prop) (by fun_prop)

theorem fluctuation_var (m n : ℕ) :
    (∫ x, (fluctuation m n x)^2 ∂iid) = ∑ j ∈ Ico m n, 1 / ((j:ℝ)+1)^4 := by
  unfold fluctuation
  rw [← variance_eq_integral (window_mem m n).aemeasurable,window,
    IndepFun.variance_sum (fun j _ => term_mem j) (fun _ _ _ _ h => term_independent.indepFun h)]
  simp only [term_var]

lemma quartic_bound (hm : 0 < m) :
    1 / ((m:ℝ)+1)^4 ≤ 1 / (3 * (m:ℝ)^3) - 1 / (3 * ((m:ℝ)+1)^3) := by
  have t : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  nlinarith [sq_nonneg (m:ℝ)]

lemma tail_variance (hm : 0 < m) (h : m ≤ n) :
    (∫ x, (fluctuation m n x)^2 ∂iid) ≤ 1 / (3 * (m:ℝ)^3) := by
  rw [fluctuation_var]
  refine le_trans (sum_le_sum (fun j hj => quartic_bound (hm.trans_le (mem_Ico.mp hj).1))) ?_
  have e := sum_Ico_sub (fun j : ℕ => -(1 / (3 * (j:ℝ)^3))) h
  simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at e
  rw [e]
  exact sub_le_self _ (by positivity)

theorem fluctuation_bound (hm : 0 < m) (h : m ≤ n) :
    (∫ x, |fluctuation m n x| ∂iid) ≤ Real.sqrt (1 / (3 * (m:ℝ)^3)) :=
  (mean_le_root (fluctuation_mem m n)).trans (Real.sqrt_le_sqrt (tail_variance hm h))

end AtgCheck.Scored.Mixture
