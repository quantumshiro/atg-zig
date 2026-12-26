import AtgCheck.AppScoredLift

/-! Proposition B.6 and Theorem B.1 for prices on a whole flat.
The proof also admits an empty spanning family in rank zero. -/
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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R]
  {ν : Measure E} {v : Columns K I R} (p : Price K E)


omit [LinearOrder I] [LinearOrder R] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma basisMax_empty [IsEmpty R] (hv : spans v) (b : I → Pos E) :
    basisMax v hv b = 0 := by
  funext z
  obtain ⟨e,_,h⟩ := attained_basis hv (weights b z)
  simp [basisMax,h,total]

theorem lift_basis (hp : Conic p) (law : Logistic ν) (hv : spans v) (b : I → Pos E) :
    Integrable (basisMax v hv b) ν ∧ Φ v p b = ∫ z, basisMax v hv b z ∂ν := by
  cases isEmpty_or_nonempty I with
  | inr _ => exact lift_nonempty p hp law hv b
  | inl empty =>
    obtain ⟨e,_,_⟩ := attained_basis hv (weights b 0)
    let _ : IsEmpty R := Function.isEmpty e
    have h := scale v p b hv hp (le_refl (0:ℝ))
    rw [show (fun i => (0:ℝ) • b i) = b by exact funext fun i => isEmptyElim i,
      zero_mul] at h
    simp [basisMax_empty hv,h]

theorem flat_expectation (hp : p.d = dist) (law : Logistic ν) (hv : spans v) (b : I → Pos E) :
    Integrable (basisMax v hv b) ν ∧ Φ v p b = ∫ z, basisMax v hv b z ∂ν := by
  obtain ⟨q,s,hq,hs,l,u⟩ := bracket p hp
  obtain ⟨m,e⟩ := lift_basis q hq law hv b
  exact ⟨m,le_antisymm ((price_mono v p b s hv u).trans_eq (lift_basis s hs law hv b).2)
    (e.symm.trans_le (price_mono v q b p hv l))⟩

def meanBasis (ν : Measure E) (v : Columns K I R) (hv : spans v) (b : I → Pos E) :=
  ∫ z, basisMax v hv b z ∂ν

def ScoredLimit (b : I → Pos E) (M : ℕ → ℝ) (F : ℝ) : Prop :=
  Tendsto (fun n : ℕ => M n / n) atTop (𝓝 F) ∧
    ∀ n : ℕ, 0 < n → 0 ≤ n * F - M n ∧
      n * F - M n ≤ Fintype.card I * W (univ.image (fun i => (b i).1)) * Real.log (n+1)

theorem scored_price (hp : p.d = dist) (law : Logistic ν) (hv : spans v) (b : I → Pos E) :
    ScoredLimit b (amount v p b) (meanBasis ν v hv b) := by
  rw [meanBasis,← (flat_expectation p hp law hv b).2]
  exact ⟨amount_limit v p b hv,fun _ hn => finite_length _ _ _ _ ((spanning v).mpr hv) hp hn⟩

end AtgCheck.Scored
