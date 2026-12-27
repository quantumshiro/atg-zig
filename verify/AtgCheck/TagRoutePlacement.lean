import AtgCheck.TagRouteTerminals

/-! Bind the real spectral bound to the actual local fixed-history tensor, measured on the cell record and with all external noncatalyst pins at the origin. -/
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

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

open TensorRate TensorRate.Copy StageDescent
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {M den : ℝ} {i : I}

structure Placement (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (k : ℕ) (M den : ℝ) (i : I) where
  frame : Euc.Space k →ₗᵢ[ℝ] F
  L : Tensor.Layout F (Y i)
  external : L.supp ⊆ Space.terminals frame
  route : S.Hist i → Space.Network L
  evaluates (h : S.Hist i) (x : Y i) : (S.read i h x:ℝ) = (route h).run x
  cost (h : S.Hist i) : M*(route h).length ≤ (D.cost i h).cross / den

namespace Placement
variable {D} (A : D.Placement F k M den i)

def rate (D : S.Display b) (i : I) (M den : ℝ) (z : D.Code) := (D.localRecord z i).cross / den / M
def gates (D : S.Display b) (i : I) (z : D.Code) (h : S.Hist i) (x : Y i) :=
  ((D.cells i).select (z i) h x : ℝ)

variable [Finite (Y i)]

lemma costAt (m : 0 < M) (z : D.Code) (h : S.Hist i) :
    Frame.cost A.L (gates D i z h) (rate D i M den z) := by
  by_cases t : (D.cells i).record h = z i
  · have eq : gates D i z h = (A.route h).run := by
      funext x
      simp only [gates,Cell.select,if_pos t]
      exact A.evaluates h x
    rw [eq]
    have e : (D.localRecord z i).cross = (D.cost i h).cross := by
      rw [localRecord,← t]
      exact congrArg Meter.cross (Meter.roundTrip _ (D.fits i h))
    intro q
    refine ((A.route h).cost q).mono ?_
    rw [rate,e,le_div_iff₀ m,mul_comm]
    exact A.cost h
  intro q ne
  exfalso
  apply ne
  rw [tensorObj_zero]
  funext x
  simp [gates,Cell.select,t]

end Placement
end Stage.Display
end Digit

end AtgCheck.TagRoute
