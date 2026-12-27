import AtgCheck.TagRouteAssemble

/-! Only local linkage between physical accounts and the propagated shifts remains at the finite interface. Structural widths and timing are independent of the precision. -/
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


namespace Rates
open Traffic
variable {C : ClockFor K} {M d r c cost w' h β : ℕ} {Z : Type}
  [Fintype I] [Fintype J] [Fintype Z]
  {units : Units P M d} {axis : Z → Fin k}
  {hu : 0 < volume I J g w}

def buffers (C : ClockFor K) (r : ℕ) := C.spec.steps*r

abbrev Input (C : ClockFor K) (r c : ℕ) (I J : Type) [Fintype I] [Fintype J]
    (g w : ℕ) (hu : 0 < volume I J g w) :=
  spec C (buffers C r + 1) c (volume I J g w) hu

abbrev Price (C : ClockFor K) (r c : ℕ) (I J : Type) [Fintype I] [Fintype J]
    (g w h w' : ℕ) (hu : 0 < volume I J g w) (units : Units P M d) :=
  budget C (buffers C r + 1) c I J g w h w' hu units

variable {S : Digit.Stage (Input C r c I J g w hu) (Call.Fleet I J g w Z) C.spec.steps}
  {A : Call.History axis (r*Call.size J g w) S} {D : S.Display β}

theorem ready (accounts : Accounts C (Price C r c I J g w h w' hu units)
    J L H g w h w' D)
    (reserve : Fintype.card Z = rate C*(2^g*w))
    (steps : C.spec.steps ≤ g)
    (positive : 0 < w) [Nonempty I] [Nonempty J]
    (program : Call.Program axis _ I J g w cost _ A)
    (paid : A.settled D (Price C r c I J g w h w' hu units))
    (bits : Call.logHist J g w cost C.spec.steps ≤ Call.size J g w)
    (fee : Fintype.card I * (2*(k:ℝ)*Call.logHist J g w cost C.spec.steps)
      ≤ (volume I J g w:ℝ)/(2*(M:ℝ))) :
    Call.Protocol A D (Price C r c I J g w h w' hu units)
      cost (buffers C r) c (volume I J g w) where
  stage := program
  radius := by rw [reserve]; rfl
  amount := rfl
  volume := rfl
  registered := accounts.agrees
  settled := paid
  buffers := (Nat.mul_assoc ..).symm.le
  bits := bits
  fee := fee
  limits := digits C _ _ _ hu
  margin := safe C _ _ _ hu (steps.trans (Rates.steps I J g positive))

end Rates
end Hardware

end AtgCheck.TagRoute
