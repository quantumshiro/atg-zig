import AtgCheck.TagRouteCarrier

/-! Run one simultaneous substitution on the entire family of live kernels. The physical operation constructs the contraction identity, the new prices, and the total mass estimate. -/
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

namespace History
variable {H : History axis m S}
namespace Round
variable (R : H.Round)

def action : S.Action where
  atCell i h := (R.patch i h).act (H.row i h).body
  correct i h x := by
    rw [H.correct]
    exact (R.patch i h).cut _ x
  width := R.width

def next : History axis m R.action.grow where
  row i h :=
    let Q := R.patch i h.1
    let u := H.row i h.1
    ⟨Q.next h.2,Q.apply h.2 u.body,u.paid+R.charge i h.1 h.2⟩
  correct i h := ((R.patch i h.1).output h.2 (H.row i h.1).body).symm
  mass i h := by
    rw [Nat.succ_mul]
    exact (R.patch i h.1).enough h.2 (H.mass i h.1) (R.room i h.1)
  price φ i h :=
    (R.patch i h.1).price h.2 (H.price φ i h.1) (R.sites φ i h.1) (R.covered φ i h.1 h.2)

lemma buffered (ok : l*m ≤ j) : R.action.Buffered j := by
  intro i h x
  exact ((R.patch i h).board.cut.cost (H.mass i h) x).trans
    (pow_le_pow_right₀ (by norm_num) ok)

end Round
end History
end Call

end AtgCheck.TagRoute
