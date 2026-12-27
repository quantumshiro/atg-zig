import AtgCheck.TagRouteReport

/-! A cell record comes from its parent executions and flag count. These hypotheses are local to a history. The coupled public test, including the 25U bound, is proved for the complete product. -/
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


open Traffic Packing
variable {C : ClockFor K} {M d m w' h j : ℕ}

open Substitution
variable [Fintype I] [Fintype J] {p : Parameters} {B : Budget p j}
  {Y : I → Type} {S : Digit.Stage p Y j} {b : ℕ}

structure Terms (C : ClockFor K) (B : Budget p j) (I J : Type)
    [Fintype I] [Fintype J] (g w h w' : ℕ) : Prop where
  units : Units P B.M B.den
  width : (w':ℝ) ≤ P.fee*w
  rate : B.extra = price C.localRules
  child : B.child = 2*h*w'
  volume : p.U = ↑(Fintype.card I*(Fintype.card J*(2^g*w)):ℕ)
  axes : B.reserve = Fintype.card I*(Fintype.card J*(Hardware.rate C*(2^g*w)))

structure Accounts (C : ClockFor K) (B : Budget p j) (J : Type) [Fintype J]
    (L H g w h w' : ℕ) (D : S.Display b) where
  terms : Terms C B I J g w h w'
  fleet (i : I) : S.Hist i → J → Carrier C L H g w h w'
  counts (i : I) (r : S.Hist i) :
    Fleet.corrections (fleet i r) = (S.meter i r).extra
  meters (i : I) (r : S.Hist i) : D.cost i r = Fleet.report (fleet i r) B.M B.den

namespace Accounts
variable {D : S.Display b} (A : Accounts C B J L H g w h w' D)

def all (r : S.Plan) := fun i => A.fleet i (r i)
def current (r : S.Plan) := fun i => S.meter i (r i)

theorem record (r : S.Plan) :
    D.record (D.issue r) = Fleet.record (A.all r) B.M B.den (current r) := by
  rw [D.join]
  exact congrArg Meter.join (funext fun i => congrArg _ (A.meters i (r i)))

include A

theorem main (r : S.Plan) : B.main (D.record (D.issue r)) := by
  rw [A.record,Budget.main,Budget.length,Budget.K,A.terms.rate,A.terms.axes,
    A.terms.volume,add_comm (2*_ * _)]
  exact Fleet.cost _ _ A.terms.units (fun i => A.counts i _)

theorem layout (r : S.Plan) : B.layout (D.record (D.issue r)) := by
  rw [A.record,Budget.layout,Budget.cost,Budget.transport,Budget.length,Fleet.aggregate,
    Nat.cast_add,add_div]

theorem packed (r : S.Plan) : B.packed (D.record (D.issue r)) := by
  rw [A.record,Budget.packed,Budget.volume,Budget.transport,A.terms.child,A.terms.volume]
  exact Fleet.enabled _ _ A.terms.units A.terms.width

theorem agrees : D.agrees (fun z => B.allow (D.record z)) :=
  fun r pass => B.check _ pass (A.main r) (A.layout r) (A.packed r)

theorem full (r : S.Plan) (pass : (D.record (D.issue r)).accepts p)
    (e : ¬ B.discard (D.record (D.issue r))) :
    B.volume (D.record (D.issue r)) ≤ 25*p.U :=
  B.physical _ (A.agrees r pass) e (A.packed r)

end Accounts
end Hardware

end AtgCheck.TagRoute
