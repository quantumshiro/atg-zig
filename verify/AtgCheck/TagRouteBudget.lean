import AtgCheck.TagRouteHistory

/-! Structural correction allowance and the public classification. Each retained record has at most 12U horizontal length. The raw 25U packing bound leaves the stated 100U public cap. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open Substitution

structure Budget (p : Parameters) (l : ℕ) where
  M : ℕ
  reserve : ℕ
  den : ℕ
  child : ℕ
  extra : ℝ
  radius : 0 < M
  positive : 0 < den
  nonneg : 0 ≤ extra
  allowance : extra*l*(2*p.δ) ≤ 1

namespace Budget
variable {p : Parameters} (B : Budget p l) (R : Meter l)

def K := 2*(B.M:ℝ)*B.reserve
def length := (R.gross:ℝ)/B.den
def cost := (R.cross:ℝ)/B.den
def transport := (R.short:ℝ)/B.den
def volume := (R.enabled:ℝ)*B.child

def discard := B.cost R < B.K - p.U
def main := B.length R ≤ B.K + 10*p.U + B.extra*R.extra
def layout := B.cost R + B.transport R ≤ B.length R
def packed := B.volume R ≤ 2*B.transport R + p.U

def allow := B.length R ≤ B.K+11*p.U ∧ B.layout R ∧ (B.discard R ∨ B.volume R ≤ 100*p.U)

lemma overrun (pass : R.accepts p) : B.extra*R.extra ≤ p.U := by
  refine (mul_le_mul_of_nonneg_left (R.valid p pass) B.nonneg).trans ?_
  have u : 0 ≤ p.U := zero_le_one.trans p.u
  linarith only [mul_le_mul_of_nonneg_right B.allowance u]

theorem check (pass : R.accepts p) (len : B.main R)
    (links : B.layout R) (calls : B.packed R) :
    B.allow R := by
  unfold main at len
  have cost : B.length R ≤ B.K + 11*p.U := by linarith only [len,B.overrun R pass]
  refine ⟨cost,links,?_⟩
  by_cases e : B.discard R
  · exact Or.inl e
  apply Or.inr
  unfold discard at e
  unfold layout at links
  unfold packed at calls
  linarith only [cost,links,calls,e,p.u]

theorem retained (h : B.allow R) (e : ¬ B.discard R) :
    B.transport R ≤ 12*p.U ∧ B.volume R ≤ 100*p.U := by
  refine ⟨?_,h.2.2.resolve_left e⟩
  unfold discard at e
  have z := h.2.1
  unfold layout at z
  linarith only [z,h.1,e]

theorem physical (h : B.allow R) (e : ¬ B.discard R) (a : B.packed R) :
    B.volume R ≤ 25*p.U := by
  unfold packed at a
  linarith only [a,(B.retained R h e).1]

end Budget

end AtgCheck.TagRoute
