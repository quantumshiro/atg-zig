import AtgCheck.AppScoredRates

/-! The maximum over indexed bases is monotone, subadditive and
Lipschitz for the uniform metric. Common shifts are exact. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v) {a b : I → ℝ}

lemma total_le (hv : spans v) (w : I → ℝ) {e : R → I} (h : LinearIndependent K (v ∘ e)) :
    total w e ≤ optimum v hv w :=
  le_sup' (total w) (show e ∈ bases v from mem_filter.mpr ⟨mem_univ _,h⟩)

lemma optimum_le (hv : spans v) (c : ℝ) (h : ∀ e : R → I, LinearIndependent K (v ∘ e) → total a e ≤ c) :
    optimum v hv a ≤ c := by
  obtain ⟨e,he,f⟩ := attained_basis hv a
  exact f.trans_le (h _ he.lin)

lemma optimum_mono (hv : spans v) (h : ∀ i, a i ≤ b i) :
    optimum v hv a ≤ optimum v hv b :=
  optimum_le hv _ fun e he => (sum_le_sum fun r _ => h (e r)).trans (total_le hv b he)

lemma optimum_add (hv : spans v) (a b : I → ℝ) :
    optimum v hv (fun i => a i + b i) ≤ optimum v hv a + optimum v hv b := by
  refine optimum_le hv _ fun e he => ?_
  rw [total,sum_add_distrib]
  exact add_le_add (total_le hv a he) (total_le hv b he)

theorem optimum_shift (hv : spans v) (a : I → ℝ) (t : ℝ) :
    optimum v hv (fun i => a i + t) = optimum v hv a + Fintype.card R * t := by
  have h (e : R → I) : total (fun i => a i + t) e = total a e + Fintype.card R * t := by
    simp [total,sum_add_distrib]
  refine le_antisymm (optimum_le hv _ fun e he => (h e).trans_le
    (add_le_add_left (total_le hv _ he) _)) ?_
  obtain ⟨e,he,f⟩ := attained_basis hv a
  rw [f,← h]
  exact total_le hv _ he.lin

lemma optimum_scale (hv : spans v) (a : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    optimum v hv (fun i => t * a i) = t * optimum v hv a := by
  have h (e : R → I) : total (fun i => t * a i) e = t * total a e := by simp [total,mul_sum]
  refine le_antisymm (optimum_le hv _ fun e he => (h e).trans_le
    (mul_le_mul_of_nonneg_left (total_le hv _ he) ht)) ?_
  obtain ⟨e,he,f⟩ := attained_basis hv a
  rw [f,← h]
  exact total_le hv _ he.lin

lemma optimum_dist (hv : spans v) {t : ℝ} (h : ∀ i, a i ≤ b i + t) :
    optimum v hv a ≤ optimum v hv b + Fintype.card R * t :=
  (optimum_mono hv h).trans_eq (optimum_shift hv b t)

open MeasureTheory
variable [MeasurableSpace E] {ν : Measure E}

omit [Field K] [Fintype R] [Fintype I] in
lemma integrable_peak {s : Finset I} (hs : s.Nonempty) {f : I → E → ℝ}
    (g : ∀ i, Integrable (f i) ν) :
    Integrable (fun z => s.sup' hs (fun i => f i z)) ν := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | insert x s _ ih =>
    by_cases ne : s.Nonempty
    · simp only [sup'_insert ne]
      exact (g x).sup (ih ne)
    obtain rfl := not_nonempty_iff_eq_empty.mp ne
    simpa using g x

lemma optimum_int (hv : spans v) {f : I → E → ℝ} (h : ∀ i, Integrable (f i) ν) :
    Integrable (fun z => optimum v hv (fun i => f i z)) ν :=
  integrable_peak (f := fun e z => total (fun i => f i z) e) (bases_ne hv)
    (fun _ => integrable_finsetSum _ fun _ _ => h _)

end AtgCheck.Scored
