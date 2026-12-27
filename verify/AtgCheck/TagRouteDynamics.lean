import AtgCheck.TagRouteSnoc

/-! The complete run from independent local cuts. Coupled truncation, the signed exterior path sum and the final cU precision follow by induction from each action and its buffer bound. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage
variable [Fintype I] {Y : I → Type}

inductive Runs (f : (∀ i, Y i) → ℚ) : ∀ {l}, Stage p Y l → Prop
  | start {S : Stage p Y 0} (eq : S.value = f) : Runs f S
  | step {l : ℕ} {S : Stage p Y l} (h : Runs f S) (A : S.Action) (ok : A.admits) :
      Runs f A.grow

namespace Runs
variable {f : (∀ i, Y i) → ℚ} {S : Stage p Y l} (h : Runs f S)
include h

theorem contraction :
    ∃ T : Chain p (∀ i, Y i) l, T.state 0 = f ∧ T.state l = S.value := by
  induction h with
  | @start S eq => exact ⟨Chain.nil p S.value,eq,rfl⟩
  | @step l S h A ok ih =>
    obtain ⟨T,a,b⟩ := ih
    refine ⟨T.snoc (A.operation ok) (b.trans (A.initial ok).symm),?_,?_⟩
    · simpa [Chain.snoc] using a
    simpa [Chain.snoc] using A.final ok

theorem near {c U : ℕ} (safe : Chain.safe p l U c) (x : ∀ i, Y i) :
    Near (c*U) (f x) (S.value x) := by
  obtain ⟨T,a,b⟩ := h.contraction
  rw [← a,← b]
  exact T.near safe x

end Runs
end Stage
end Digit

end AtgCheck.TagRoute
