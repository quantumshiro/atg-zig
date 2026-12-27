import AtgCheck.TagRouteParents
import AtgCheck.StageDescentLayer

/-! Move the cU error relation into the real grid of §14. It survives arbitrary current signed exterior factors of size at most one. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open StageDescent
lemma toClose {x y : ℚ} (h : Near n x y) : Close n n x y := by
  obtain ⟨d,e⟩ := h
  refine ⟨(2:ℝ)^n * d,⟨d,by simp⟩,?_⟩
  rw [Real.norm_eq_abs]
  have a := (Rat.cast_le (K:=ℝ)).mpr e
  push_cast at a
  simpa [zpow_neg] using a

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

def product (z : D.Code) (x : ∀ i, Y i) := ∏ i, D.tensor z i (x i)

lemma factored {f : (∀ i, Y i) → ℚ} {c U : ℕ} (run : Runs f S)
    (safe : Chain.safe p l U c) (ok : D.Code → Prop) (a : D.agrees ok)
    (x : ∀ i, Y i) (e : ℤ) (he : Coeff 0 e) :
    Close (c*U) (c*U) ((e:ℝ) * f x)
      (∑ z : D.Outputs ok, (2:ℝ)^D.power ok z * (↑(e*D.product z.val x):ℝ)) := by
  have h := run.near safe x
  rw [D.restrict ok a] at h
  have r := toClose (h.mul_coeff he (n:=c*U) (by omega))
  simp only [equation,mul_sum,Rat.cast_sum,Rat.cast_mul,Rat.cast_zpow,Rat.cast_ofNat,
    Rat.cast_intCast,Rat.cast_prod] at r
  convert r using 1
  refine sum_congr rfl fun z _ => ?_
  simp only [product,Int.cast_mul,Int.cast_prod]
  rw [mul_left_comm]

end Stage.Display
end Digit

end AtgCheck.TagRoute
