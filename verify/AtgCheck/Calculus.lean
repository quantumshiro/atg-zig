import AtgCheck.Lifting
import AtgCheck.Width
import OAI.NumberTheory.Transcendence.TensorRate.Copy.UniformBounds
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Divisibility
import OAI.NumberTheory.Transcendence.TensorRate.Copy.CostReduction

/-! Price calculus on Euclidean terminals, including the simultaneous
probe result, for real and complex spectra. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

theorem patch : Patch := by
  let := PriceCorrespondence.holds
  exact Patch.of_prerequisites convex_diagonal_law

theorem basics : Basics where
  all K E _ _ _ _ _ _ _ := by
    let := PriceHull.of_prerequisites
    let := patch
    exact calculus K fun p => funext p.wid_eq

theorem units_law : UnitsLaw := UnitsLaw.of_prerequisites
theorem example_law : Example := Example.of_prerequisites

end AtgCheck.High
