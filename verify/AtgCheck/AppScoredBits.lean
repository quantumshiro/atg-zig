import AtgCheck.AppScoredExamples

/-! Changing units. Scores in bits are added to the unscaled rate.
The same random vector supplies every column, divided by ln 2. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R] (v : Columns K I R)
  (r : Rates K E) (b : I → Pos E)

def nats (b : I → Pos E) (i : I) : Pos E := ((b i).1,Real.log 2 * (b i).2)

def bitsM (n : ℕ) := M v r (nats b) n / Real.log 2

lemma M_best (hv : spans v) (n : ℕ) :
    ∃ k, Live (determinant v) n k ∧ M v r b n = rated v r b n k := by
  have h := tables_ne _ ((spanning v).mpr hv) n
  obtain ⟨d,hd,e⟩ := exists_mem_eq_sup' h (fun d => rated v r b n (lift d))
  exact ⟨lift d,(mem_filter.mp hd).2,(dif_pos h).trans e⟩

lemma binary_score (k : Degree I) :
    rated v r (nats b) n k / Real.log 2 =
      r (object (determinant v) (fun i => (b i).1) n k) + score (fun i => (b i).2) k := by
  simp only [rated,nats,score,mul_assoc,← mul_sum,← mul_add]
  field_simp [log_pos.ne']

theorem bits_best (hv : spans v) (n : ℕ) :
    IsGreatest {x | ∃ k, Live (determinant v) n k ∧
      r (object (determinant v) (fun i => (b i).1) n k) + score (fun i => (b i).2) k = x}
      (bitsM v r b n) := by
  obtain ⟨k,h,e⟩ := M_best v r (nats b) hv n
  constructor
  · exact ⟨k,h,(binary_score v r b k).symm.trans (by rw [bitsM,e])⟩
  rintro _ ⟨l,g,rfl⟩
  rw [← binary_score]
  exact div_le_div_of_nonneg_right (rated_le r hv (nats b) g) log_pos.le

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def bitWeights (b : I → Pos E) (z : E) (i : I) := (b i).2 + ⟪z,(b i).1⟫ / Real.log 2

omit [LinearOrder I] [LinearOrder R] in
lemma bit_max (hv : spans v) (z : E) :
    optimum v hv (bitWeights b z) = basisMax v hv (nats b) z / Real.log 2 := by
  have e : weights (nats b) z = fun i => Real.log 2 * bitWeights b z i := by
    funext i
    simp only [weights,bitWeights,nats,pay,mul_add,mul_div_cancel₀ _ log_pos.ne',add_comm]
  rw [basisMax,e,optimum_scale hv _ log_pos.le,mul_div_cancel_left₀ _ log_pos.ne']

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {ν : Measure E}

def bitMean (ν : Measure E) (v : Columns K I R) (hv : spans v) (b : I → Pos E) :=
  ∫ z, optimum v hv (bitWeights b z) ∂ν

theorem binary_exterior (hr : r.d = dist) (law : Logistic ν) (hv : spans v) :
    Tendsto (fun n : ℕ => bitsM v r b n / n) atTop (𝓝 (bitMean ν v hv b)) ∧
    ∀ n : ℕ, 0 < n → 0 ≤ n * bitMean ν v hv b - bitsM v r b n ∧
      n * bitMean ν v hv b - bitsM v r b n ≤
        Fintype.card I * W (univ.image (fun i => (b i).1)) * Real.logb 2 (n+1) := by
  obtain ⟨t,g⟩ := (scored_exterior r hr law hv (nats b)).2
  have e : bitMean ν v hv b = meanBasis ν v hv (nats b) / Real.log 2 := by
    simp only [bitMean,bit_max,meanBasis,integral_div]
  rw [e]
  constructor
  · simpa only [bitsM,div_right_comm (M v r (nats b) _) (Real.log 2)] using
      t.div_const (Real.log 2)
  intro n hn
  have h := g n hn
  rw [bitsM,← mul_div_assoc,← sub_div,Real.logb,← mul_div_assoc]
  exact ⟨div_nonneg h.1 log_pos.le,div_le_div_of_nonneg_right h.2 log_pos.le⟩

end AtgCheck.Scored
