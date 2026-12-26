import AtgCheck.SharpBound
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Correlation

/-! The full, unconditional two-error and correlation inequalities in all
positive finite dimensions. The selected price supplies the missing flat. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {E K : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E] [RCLike K]


theorem result : Sharp K E := sharp ⟨selectPrice E, selected_distance E⟩

theorem correlation : Copy.Correlation := by
  let := High.patch
  let := barrier
  exact Correlation.of_prerequisites

theorem agreement : Agreement K E :=
  correlation.agreement K E ⟨selectPrice E, selected_distance E⟩

/-- (1.1), including the case of a shared index of support one. -/
theorem stability (s : Finset E) (b : Bundle E) (hb : b.On s)
    (Z L G : b.Index → K) (B Q : ℕ) (hq : 0 < Q)
    (eq : b.Y K = Z + L + G) (hz : ∀ i, Grid 2 (-(B:ℤ)) (Z i))
    (hg : ∀ i, Grid 2 Q (G i)) :
    let α := Real.logb 2 (1+3*(fro L/fro (b.Y K)))
    let β := (B:ℝ)/(B+Q:ℝ)
    α+β < 1 → Z ≠ 0 ∧ (1-α-β)*(b.charge W - P (tensorObj b.layout Z)) ≤
      (α+β) * Metric.diam (s : Set E) * bits b.Index + W s * Real.logb 2 3 := by
  intro a c lt
  have split : Split (b.Y K) Z L G a c :=
    ⟨eq,le_rfl,.inr ⟨2,B,Q,by norm_num [Valid],hq.ne',hz,hg,rfl⟩,by linarith⟩
  exact ⟨(result.bound s b hb Z L G a c split).1,result.trace_bound s b hb Z L G a c split⟩

end AtgCheck.Barrier
