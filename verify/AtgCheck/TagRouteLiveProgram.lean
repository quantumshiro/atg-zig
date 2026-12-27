import AtgCheck.TagRouteTurn

/-! Derive the entire global numerical process from local signed patches. Both the number of tags and the growth of ordered-word mass enter the threshold. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent Digit
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {axis : Z → Fin k}
  [Fintype Z] [Fintype J] [Fintype I]
  {g w m j r β : ℕ} {p : Substitution.Parameters}
  {S : Digit.Stage p (Fleet I J g w Z) l}

inductive Program (axis : Z → Fin k) (p : Substitution.Parameters)
    (I J : Type) [Fintype I] [Fintype J] (g w cost m : ℕ) :
    ∀ {l} {S : Digit.Stage p (Fleet I J g w Z) l}, History axis m S → Prop
  | start : Program axis p I J g w cost m (first axis p I J g w m)
  | step {l : ℕ} {S : Digit.Stage p (Fleet I J g w Z) l} {H : History axis m S}
      (prior : Program axis p I J g w cost m H) (R : H.Round)
      (format : R.action.Format (Fintype.card J * 2^g) cost w) :
      Program axis p I J g w cost m R.next

namespace Program
variable {H : History axis m S} {cost B : ℕ} (T : Program axis p I J g w cost m H)
include T

lemma process (v : l*m ≤ B*size J g w) : Process p I J g w cost B Z S := by
  induction T with
  | start => exact .start
  | @step j S H _ R f ih =>
    rw [Nat.succ_mul] at v
    have t : j*m ≤ B*size J g w := by omega
    exact .step (ih t) R.action f (R.buffered t)

lemma limited : S.Limited (Fintype.card J*2^g) g cost w := by
  induction T with
  | start => exact Call.limited _ _ _ _ _ _ (Fintype.card_fin _)
  | step _ R f ih => exact R.action.branch ih f

theorem execute (v : l*m ≤ B*size J g w)
    (room : Digit.Stage.size (Fintype.card J * 2^g) g cost w l ≤ size J g w)
    (u : (↑((B+1)*Hardware.Rates.volume I J g w:ℕ):ℝ) ≤ p.b*p.U) :
    Digit.Stage.Runs target S := (T.process v).execute room u

end Program
end Call

end AtgCheck.TagRoute
