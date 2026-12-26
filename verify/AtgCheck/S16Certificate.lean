import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Definition 16.1. The bound may express a spectral or a cut-rank
inequality. It must hold on all specializations. Only the chosen
specialization is subject to the magnitude constraint. -/
noncomputable section
namespace AtgCheck.Transfer
open scoped Classical

structure Certificate {I : Type} (P : (I → ℂ) → ℝ → Prop) (V : I → ℂ) (u : ℝ) (ι : Type) where
  φ : I → MvPolynomial ι ℤ
  z : ι → ℂ
  represents : ∀ i, V i = MvPolynomial.eval₂ (Int.castRingHom ℂ) z (φ i)
  valid : ∀ z', P (fun i => MvPolynomial.eval₂ (Int.castRingHom ℂ) z' (φ i)) u

namespace Certificate
variable {ι I : Type} {P : (I → ℂ) → ℝ → Prop} {V : I → ℂ} {u : ℝ}

structure Fits (c : Certificate P V u ι) (d h : ℕ) (M : ℝ) : Prop where
  degree : ∀ i, (c.φ i).totalDegree ≤ d
  mass : ∀ i, ∑ k ∈ (c.φ i).support, ((c.φ i).coeff k).natAbs ≤ h
  assignment : ∀ j, ‖c.z j‖ ≤ M

def atPoint (c : Certificate P V u ι) (x : ι → ℂ) (i : I) :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) x (c.φ i)

theorem selected (c : Certificate P V u ι) : P V u := by
  have e : V = c.atPoint c.z := funext c.represents
  exact e.symm ▸ c.valid c.z

theorem change (c : Certificate P V u ι) (x : ι → ℂ) : P (c.atPoint x) u :=
  c.valid x

theorem conjugate (c : Certificate P V u ι) : P (fun i => star (V i)) u := by
  have eq : (fun i => star (V i)) = c.atPoint (fun j => star (c.z j)) := by
    ext i
    simp [c.represents i,atPoint,MvPolynomial.eval₂_eq]
  rw [eq]
  exact c.valid _

end Certificate
end AtgCheck.Transfer
