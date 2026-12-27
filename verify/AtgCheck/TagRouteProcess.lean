import AtgCheck.TagRoutePathCost

/-! The tagged contraction process. Each step needs bounded buffer encodings for one history in one cell. All address bits, counts, global thresholds and mask effects are included in the proof. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open Digit Substitution
variable [Fintype I] [Fintype J] {p : Parameters}
  {g w cost B j r : ℕ} {Z : Type}

abbrev Bits (w : ℕ) := Fin w → Bool
abbrev Packet (g w : ℕ) (Z : Type) := Call (Fin (2^g)) (Bits w) Z
abbrev Fleet (I J : Type) (g w : ℕ) (Z : Type) := fun _ : I => J → Packet g w Z
def size (J : Type) [Fintype J] (g w : ℕ) := Fintype.card J*(2^g*w)

def target (x : ∀ i, Fleet I J g w Z i) := (tensor x:ℚ)

inductive Process (p : Parameters) (I J : Type) [Fintype I] [Fintype J]
    (g w cost B : ℕ) (Z : Type) : ∀ {j}, Stage p (Fleet I J g w Z) j → Prop
  | start : Process p I J g w cost B Z (prepare p I J (Fin (2^g)) (Bits w) Z)
  | step {j : ℕ} {S : Stage p (Fleet I J g w Z) j}
      (prior : Process p I J g w cost B Z S) (A : S.Action)
      (format : A.Format (Fintype.card J * 2^g) cost w)
      (buffers : A.Buffered (B*size J g w)) :
      Process p I J g w cost B Z A.grow

namespace Process
variable {S : Stage p (Fleet I J g w Z) j} (h : Process p I J g w cost B Z S)
include h

theorem limited : S.Limited (Fintype.card J * 2^g) g cost w := by
  induction h with
  | start => exact Call.limited _ _ _ _ _ _ (Fintype.card_fin _)
  | step _ A f _ ih => exact A.branch ih f

theorem execute (room : Stage.size (Fintype.card J * 2^g) g cost w j ≤ size J g w)
    (u : (↑((B+1)*Hardware.Rates.volume I J g w:ℕ):ℝ) ≤ p.b*p.U) :
    Stage.Runs target S := by
  induction h with
  | start => exact beginRun p
  | @step i S prior A _ ok ih =>
    have d : Stage.size (Fintype.card J * 2^g) g cost w i ≤ size J g w := by
      apply le_trans _ room
      unfold Stage.size
      gcongr
      omega
    refine .step (ih d) A (A.cover ok prior.limited ?_)
    apply le_trans _ u
    rw [Nat.cast_le]
    refine le_trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right d (B*size J g w))) ?_
    unfold Hardware.Rates.volume size
    exact le_of_eq (by ring)

end Process
end Call

end AtgCheck.TagRoute
