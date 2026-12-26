import AtgCheck.AppCall
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Unit projections determine the law. Orthogonal transformations
preserve it. The scalar support identity therefore holds simultaneously
for every finite configuration. -/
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

variable {ν ρ : Measure E}

omit [FiniteDimensional ℝ E] in
lemma projection_Iic [IsProbabilityMeasure ν] (h : Tails ν)
    {x : E} (hx : ‖x‖ = 1) (t : ℝ) :
    ν.map (fun z => ⟪z,x⟫) (Set.Iic t) = 1 - ENNReal.ofReal ((1 + Real.exp t)⁻¹) := by
  have e : (fun z => ⟪z,x⟫) ⁻¹' Set.Iic t = {z | t < ⟪z,x⟫}ᶜ := by ext; simp
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,e,measure_compl (by measurability)
    (measure_ne_top _ _),measure_univ,← h x hx t,ofReal_measureReal]

omit [FiniteDimensional ℝ E] in
lemma char_projection (ν : Measure E) (x : E) (t : ℝ) :
    charFun (ν.map (fun z => ⟪z,x⟫)) t = charFun ν (t • x) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),charFun_apply]
  simp [inner_smul_right]

theorem unique_law [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : Tails ν) (g : Tails ρ) : ν = ρ := by
  apply Measure.ext_of_charFun
  funext v
  by_cases c : v = 0
  · simp [c]
  let x := ‖v‖⁻¹ • v
  have x1 : ‖x‖ = 1 := by simp [x,norm_smul,c]
  have e : ν.map (fun z => ⟪z,x⟫) = ρ.map (fun z => ⟪z,x⟫) := by
    apply Measure.ext_of_Iic
    intro t
    rw [projection_Iic h x1,projection_Iic g x1]
  have a := congrArg (fun μ => charFun μ ‖v‖) e
  simp only [char_projection] at a
  rwa [show ‖v‖ • x = v from smul_inv_smul₀ (norm_ne_zero_iff.mpr c) v] at a

theorem Logistic.unique (h : Logistic ν) (g : Logistic ρ) : ν = ρ := by
  let := h.prob
  let := g.prob
  exact unique_law h.tails g.tails

theorem Logistic.invariant (h : Logistic ν) (e : E ≃ₗᵢ[ℝ] E) : ν.map e = ν := by
  let := h.prob
  let := Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable (μ := ν)
  refine unique_law ?_ h.tails
  intro x hx t
  have eq : e ⁻¹' {z | t < ⟪z,x⟫} = {z | t < ⟪z,e.symm x⟫} := by
    ext z
    change t < ⟪e z,x⟫ ↔ t < ⟪z,e.symm x⟫
    rw [← e.inner_map_map z (e.symm x),e.apply_symm_apply]
  rw [measureReal_def,Measure.map_apply e.continuous.measurable (by measurability),eq]
  exact h.tails _ ((e.symm.norm_map x).trans hx) _

theorem has_logistic (p : Price K E) (hp : Conic p) :
    ∃ ν : Measure E, Logistic ν := by
  obtain ⟨μ,hi,h,_⟩ := support_law p hp (single 0)
  exact ⟨distribution μ,h.logistic⟩

theorem scalar_formula (p : Price K E) (hp : Conic p) (h : Logistic ν) (hs : s.Nonempty) :
    scalar p s = ∫ z, top hs z ∂ν := by
  obtain ⟨μ,hi,g,t⟩ := support_law p hp hs
  rw [h.unique g.logistic,g.expectation,t]

end AtgCheck.Scored
