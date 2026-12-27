import AtgCheck.TagRouteRates

/-! The equations linking global precision, the physical volume and the records are consequences of explicit parameter choices. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Hardware
open Calibration Subdivision AtgCheck.Probe.Dyadic
variable [NeZero k] [NeZero l] {P : Params} {W g w L H : ℕ}
  {K : Kit P k W l}


open Traffic
namespace Rates
variable (C : ClockFor K) (B c U : ℕ)

def volume (I J : Type) [Fintype I] [Fintype J] (g w : ℕ) :=
  Fintype.card I*(Fintype.card J*(2^g*w))

lemma positive (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (g : ℕ) (hw : 0 < w) : 0 < volume I J g w := by
  have i := Fintype.card_pos (α:=I)
  have j := Fintype.card_pos (α:=J)
  unfold volume
  positivity

lemma steps (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (g : ℕ) (hw : 0 < w) : g ≤ volume I J g w :=
  Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_right _ hw).trans
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
      (Nat.le_mul_of_pos_left _ Fintype.card_pos)))

variable [Fintype I] [Fintype J] {M den : ℕ}
  (units : Units P M den)

def budget (I J : Type) [Fintype I] [Fintype J] (g w h w' : ℕ)
    (hu : 0 < volume I J g w) (units : Units P M den) :
    Budget (spec C B c (volume I J g w) hu) C.spec.steps where
  M := M
  reserve := Fintype.card I*(Fintype.card J*(rate C*(2^g*w)))
  den := den
  child := 2*h*w'
  extra := extra C
  radius := units.size
  positive := units.pos
  nonneg := nn C
  allowance := bills C

omit [NeZero k] in
lemma fields (I J : Type) [Fintype I] [Fintype J]
    (g w h w' : ℕ) (hu : 0 < volume I J g w) (width : (w':ℝ) ≤ P.fee*w) :
    Terms C (budget C B c I J g w h w' hu units) I J g w h w' :=
  ⟨units,width,rfl,rfl,rfl,rfl⟩

end Rates
end Hardware

end AtgCheck.TagRoute
