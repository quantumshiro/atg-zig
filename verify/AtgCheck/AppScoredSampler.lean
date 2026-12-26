import AtgCheck.AppScoredAntithetic

/-! The explicit realization of Theorem B.1 and a bias estimate for
the finite truncation in exterior.Bases.scored. The bound controls
the mean. It is independent of statistical and rounding errors. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {K I R : Type} [Field K] [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v)
  (b : I → Pos E) {ρ : ℝ}


def trial (hv : spans v) (b : I → Pos E) (a : E) (m : ℕ) (w : Ω × E) :=
  paired hv b a (sample m w)

def expected (hv : spans v) (b : I → Pos E) (a : E) (m : ℕ) :=
  ∫ w, trial hv b a m w ∂joint E

def biasBound (rank d m : ℕ) (ρ : ℝ) := rank * ρ * distanceBound d m

lemma trial_int (a : E) (m : ℕ) : Integrable (trial hv b a m) (joint E) :=
  paired_int hv b (sample_int _) a

theorem tail_bias {m : ℕ} (a : E) (hρ : 0 ≤ ρ) (h : ∀ i, dist (b i).1 a ≤ ρ) (hm : 0 < m) :
    |expected hv b a m - meanBasis (vectorLaw E) v hv b| ≤
      biasBound (Fintype.card R) (Module.finrank ℝ E) m ρ := by
  rw [expected,abs_sub_comm,← paired_expectation hv b a,← integral_sub (paired_int hv b draw_int a)
    (trial_int hv b a m),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have d := ((draw_int (E := E)).sub (sample_int m)).norm
  refine le_trans (integral_mono ((paired_int hv b draw_int a).sub (trial_int hv b a m)).norm
    (d.const_mul (Fintype.card R * ρ)) ?_) ?_
  · intro w
    exact paired_dist hv b a h (draw w) (sample m w)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (displacement hm) (by positivity)

variable [LinearOrder I] [LinearOrder R] (r : Rates K E)

theorem scored_explicit (hr : r.d = dist) :
    ScoredLimit b (M v r b) (meanBasis (vectorLaw E) v hv b) :=
  (scored_exterior r hr logistic_vector hv b).2

theorem finite_approximation (hr : r.d = dist) {m n : ℕ} (a : E) (hρ : 0 ≤ ρ)
    (h : ∀ i, dist (b i).1 a ≤ ρ) (hm : 0 < m) (hn : 0 < n) :
    let ε := biasBound (Fintype.card R) (Module.finrank ℝ E) m ρ
    let δ := Fintype.card I * W (univ.image (fun i => (b i).1)) * Real.log (n+1)
    n * (expected hv b a m - ε) - δ ≤ M v r b n ∧
    M v r b n ≤ n * (expected hv b a m + ε) := by
  have t := abs_le.mp (tail_bias hv b a hρ h hm)
  have u := (scored_explicit hv b r hr).2 n hn
  have l := mul_le_mul_of_nonneg_left t.1 (Nat.cast_nonneg (α := ℝ) n)
  have g := mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg (α := ℝ) n)
  dsimp only
  constructor <;> linarith

end AtgCheck.Scored.Mixture
