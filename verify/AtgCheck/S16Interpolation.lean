import AtgCheck.S16Disc

/-! Lemma 16.6 at all dimensions and degrees, with an explicit
uniform constant depending only on the closed polydisc. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}
open MeasureTheory
open scoped ENNReal


def Scheme.row (g : Scheme n D) (m : Fin n →₀ ℕ) (i : Grid n D) :=
  if h : ∀ j, m j ≤ D then g.multiplier (fun j => ⟨m j,Nat.lt_succ_of_le (h j)⟩) i else 0

theorem Scheme.coefficients (g : Scheme n D) (p : MvPolynomial (Fin n) ℂ) (h : p.totalDegree ≤ D)
    (m : Fin n →₀ ℕ) :
    p.coeff m = ∑ i, g.row m i * MvPolynomial.eval (g.point i) p := by
  by_cases b : ∀ j, m j ≤ D
  · simp only [row,dif_pos b]
    exact g.recover h _ _ (fun _ => rfl)
  have zero : p.coeff m = 0 := by
    by_contra ne
    have e := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ne)).trans h
    apply b
    intro i
    by_cases t : i ∈ m.support
    · exact (Finset.single_le_sum (f:=fun k => m k) (fun _ _ => Nat.zero_le _) t).trans e
    exact (Finsupp.notMem_support_iff.mp t).le.trans (Nat.zero_le _)
  simp [row,b,zero]

def Polydisc.factor (p : Polydisc n) := (1+p.radius)*p.coefficient*2^n

def Polydisc.loss (p : Polydisc n) := n * (1 + Real.logb 2 p.factor)

theorem Polydisc.factor_ge_one (p : Polydisc n) : 1 ≤ p.factor :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right p.radius_pos) p.coefficient_pos)
    (one_le_pow₀ (by norm_num))

theorem log_cost {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) {F v : ℝ} (hf : 1 ≤ F)
    (h : v ≤ (F*((D:ℝ)+1)/a)^(D*n)) :
    Real.logb 2 (max 1 v) ≤ n * (1 + Real.logb 2 F) * ((D:ℝ)+1) *
        Real.logb 2 (((D:ℝ)+2)/a) := by
  have fp : 0 < F := zero_lt_one.trans_le hf
  have B : (2:ℝ) ≤ ((D:ℝ)+2)/a := by
    rw [le_div_iff₀ ha]; linarith [Nat.cast_nonneg (α:=ℝ) D]
  have u : 1 ≤ F*(((D:ℝ)+2)/a) :=
    one_le_mul_of_one_le_of_one_le hf (by linarith)
  have z : v ≤ (F*(((D:ℝ)+2)/a))^(D*n) := by
    rw [←mul_div_assoc]
    exact h.trans (by gcongr;linarith)
  apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (max_le (one_le_pow₀ u) z)).trans
  rw [Real.logb_pow,Real.logb_mul fp.ne' (by positivity),Nat.cast_mul]
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hf
  have l : 1 ≤ Real.logb 2 (((D:ℝ)+2)/a) := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) B
  have step : Real.logb 2 F + Real.logb 2 (((D:ℝ)+2)/a) ≤
      (1 + Real.logb 2 F) * Real.logb 2 (((D:ℝ)+2)/a) := by nlinarith
  have k : (D:ℝ) * n ≤ ((D:ℝ)+1)*n := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_mul k step (by linarith) (by positivity)).trans_eq (by ring)

/-- The points and weights are chosen once for every polynomial of
degree ≤ D. There are exactly (D+1)^n slots, including the zero-dimensional case. -/
theorem interpolation (p : Polydisc n) (E : Set (Domain n)) (hm : MeasurableSet E)
    (inside : ∀ x ∈ E, p.contains x) {a : ℝ} (ha : 0 < a) (mass : a ≤ p.measure.real E) (D : ℕ) :
    ∃ g : Scheme n D, Fintype.card (Grid n D) = (D+1)^n ∧
      (∀ i, g.point i ∈ E) ∧
      (∀ q : MvPolynomial (Fin n) ℂ, q.totalDegree ≤ D → ∀ m,
        q.coeff m = ∑ i, g.row m i * MvPolynomial.eval (g.point i) q) ∧
      (∀ m i, Real.logb 2 (max 1 ‖g.row m i‖) ≤
        p.loss * ((D:ℝ)+1) * Real.logb 2 (((D:ℝ)+2)/a)) := by
  obtain ⟨g,hg,le⟩ := separated p.axis p.coefficient_pos p.control E hm p.radius_pos
    (fun x hx => p.bound x (inside x hx)) ha mass D
  have hu : a ≤ 1 := mass.trans (by
    simpa [measureReal_def] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞)
      (prob_le_one (μ:=p.measure) (s:=E)))
  refine ⟨g,card_grid ..,hg,g.coefficients,?_⟩
  intro m i
  apply log_cost ha hu p.factor_ge_one
  unfold Scheme.row
  split
  · exact le _ _
  rw [norm_zero]
  have : 0 < p.factor := zero_lt_one.trans_le p.factor_ge_one
  positivity

end AtgCheck.Transfer.Interpolation
