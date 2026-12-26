import AtgCheck.AppScoredBody
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Quantitative approximation by nets. Uniform error in pair space
costs at most rank times the mean of ‖Z‖ + 1 per unit of error. -/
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

variable [Fintype I] [Fintype R] {v : Columns K I R}
  {P Q : I → Set (Pos E)} {U : I → Finset (Pos E)} {ε : ℝ}


def bodyMax (hv : spans v) (P : I → Set (Pos E)) (z : E) :=
  optimum v hv (fun i => height (P i) z)

lemma bodyMax_fin (hv : spans v) (h : ∀ i, (U i).Nonempty) :
    bodyMax hv (fun i => (U i : Set (Pos E))) = peakBasis hv h := by
  funext z
  simp only [bodyMax,peakBasis,fun i => height_fin (h i) z]

lemma bodyMax_mono (hv : spans v) (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i)) (sub : ∀ i, P i ⊆ Q i)
    (z : E) : bodyMax hv P z ≤ bodyMax hv Q z := by
  refine optimum_mono hv fun i => ?_
  obtain ⟨x,hx,e⟩ := (h i).peak z
  exact e.trans_le ((g i).le (sub i hx) z)

def Covers (P Q : I → Set (Pos E)) (ε : ℝ) :=
  ∀ i, ∀ x ∈ P i, ∃ y ∈ Q i, dist x y ≤ ε

open Metric

omit [InnerProductSpace ℝ E] [Fintype I] in
lemma covers_of_hausdorff (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i))
    (d : ∀ i, hausdorffDist (P i) (Q i) ≤ ε) : Covers P Q ε := by
  intro i x hx
  obtain ⟨y,hy,e⟩ := (g i).compact.exists_infDist_eq_dist (g i).ne x
  have b := hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).ne (g i).ne
    (h i).compact.isBounded (g i).compact.isBounded
  exact ⟨y,hy,e.symm.trans_le ((infDist_le_hausdorffDist_of_mem hx b).trans (d i))⟩

lemma bodyMax_dist (hv : spans v) (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i)) (c : Covers P Q ε)
    (z : E) : bodyMax hv P z ≤ bodyMax hv Q z + ε * (Fintype.card R * (‖z‖ + 1)) := by
  rw [mul_left_comm ε]
  refine optimum_dist hv fun i => ?_
  obtain ⟨x,hx,e⟩ := (h i).peak z
  obtain ⟨y,hy,l⟩ := c i x hx
  exact e.trans_le ((pay_dist l z).trans (add_le_add_left ((g i).le hy z) _))

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

def bodyMean (ν : Measure E) (hv : spans v) (P : I → Set (Pos E)) :=
  ∫ z, bodyMax hv P z ∂ν

def sensitivity (R : Type) [Fintype R] (ν : Measure E) :=
  ∫ z, (Fintype.card R:ℝ) * (‖z‖ + 1) ∂ν

lemma bodyMax_int (hv : spans v) (law : Logistic ν) (h : ∀ i, Body (P i)) :
    Integrable (bodyMax hv P) ν := optimum_int hv (fun i => (h i).integrable law)

lemma bodyMean_dist (hv : spans v) (law : Logistic ν) (h : ∀ i, Body (P i))
    (g : ∀ i, Body (Q i)) (c : Covers P Q ε) :
    bodyMean ν hv P ≤ bodyMean ν hv Q + ε * sensitivity R ν := by
  let := law.prob
  have hi := ((law.moment.norm.add (integrable_const (1:ℝ))).const_mul
    (Fintype.card R:ℝ)).const_mul ε
  have t := integral_mono (bodyMax_int hv law h) ((bodyMax_int hv law g).add hi)
    (bodyMax_dist hv h g c)
  rw [integral_add' (bodyMax_int hv law g) hi,integral_const_mul] at t
  exact t

theorem bodyMean_lipschitz (hv : spans v) (law : Logistic ν) (h : ∀ i, Body (P i))
    (g : ∀ i, Body (Q i)) (d : ∀ i, hausdorffDist (P i) (Q i) ≤ ε) :
    |bodyMean ν hv P - bodyMean ν hv Q| ≤ ε * sensitivity R ν := by
  have f := bodyMean_dist hv law h g (covers_of_hausdorff h g d)
  have t : ∀ i, hausdorffDist (Q i) (P i) ≤ ε := fun i => by rw [hausdorffDist_comm]; exact d i
  have u := bodyMean_dist hv law g h (covers_of_hausdorff g h t)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end AtgCheck.Scored
