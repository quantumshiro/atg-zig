import AtgCheck.AppScoredWeights

/-! Multiple placements for each column. Repeated vectors and equal
labels may both be merged without altering the pointwise optimum. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [Fintype I] [Fintype R] {v : Columns K I R} {U : I → Finset (Pos E)}

def peakBasis (hv : spans v) (h : ∀ i, (U i).Nonempty) (z : E) :=
  optimum v hv (fun i => top (h i) z)

lemma peakBasis_eq (hv : spans v) (h : ∀ i, (U i).Nonempty) (z : E) :
    basisMax (vec (lines v U)) (lines_full hv h) (pos (lines v U)) z = peakBasis hv h z := by
  refine le_antisymm (optimum_le _ _ fun e he => ?_) (optimum_le _ _ fun e he => ?_)
  · choose f hf g using fun r => mem_lines.mp (e r).prop
    have r : LinearIndependent K (v ∘ f) := (show v ∘ f = vec (lines v U) ∘ e from funext g).symm ▸ he
    exact (sum_le_sum fun i _ => pay_le (h (f i)) (hf i) z).trans (total_le hv (fun i => top (h i) z) r)
  choose x hx g using fun i => top_at (h i) z
  let f (r : R) : lines v U := ⟨(v (e r),x (e r)),mem_lines.mpr ⟨e r,hx _,rfl⟩⟩
  have h' : LinearIndependent K (vec (lines v U) ∘ f) := he
  exact (sum_congr rfl fun i _ => g (e i)).trans_le
    (total_le (lines_full hv h) (weights (pos (lines v U)) z) h')

variable [MeasurableSpace E] {ν : Measure E}

lemma peakBasis_int (law : Logistic ν) (hv : spans v) (h : ∀ i, (U i).Nonempty) :
    Integrable (peakBasis hv h) ν :=
  optimum_int hv fun i => int_top law (h i)

variable [LinearOrder R] [BorelSpace E] [FiniteDimensional ℝ E] (p : Price K E)

theorem polytope_cost (hp : p.d = dist) (law : Logistic ν)
    (hv : spans v) (h : ∀ i, (U i).Nonempty) :
    cost p (lines v U) = ∫ z, peakBasis hv h z ∂ν := by
  let := enumerate (lines v U)
  unfold cost
  rw [(flat_expectation p hp law (lines_full hv h) _).2,funext (peakBasis_eq hv h)]

end AtgCheck.Scored
