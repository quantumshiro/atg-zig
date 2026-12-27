import AtgCheck.TagRouteManifest
import AtgCheck.TagRouteSeparate

/-! Adding parent totals and then cell records gives the same closed accounts, with all low and high corrections charged once. -/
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

namespace Fleet
variable [Fintype I] [Fintype J] (A : I → J → Carrier C L H g w h w')

def record (M d : ℕ) (R : I → Meter j) :=
  Meter.join (fun i => (R i).report (report (A i) M d))

lemma aggregate (M d : ℕ) (R : I → Meter j) :
    (record A M d R).gross = (record A M d R).cross + (record A M d R).short :=
  (sum_congr rfl fun i _ => join (A i) M d).trans sum_add_distrib

lemma enabled (R : I → Meter j) (units : Units P M d) (width : (w':ℝ) ≤ P.fee*w) :
    ((record A M d R).enabled:ℝ)*(2*h*w':ℕ) ≤ 2*(((record A M d R).short:ℝ)/d)+
      ↑(Fintype.card I*(Fintype.card J*(2^g*w)):ℕ) := by
  have e := sum_le_sum (s:=univ) fun i _ => packed (A i) units width
  rw [sum_add_distrib,← sum_mul,← mul_sum,← sum_div,sum_const,card_univ,nsmul_eq_mul] at e
  simp only [record,Meter.join,Meter.report,Nat.cast_sum,Nat.cast_mul] at *
  exact e

lemma cost (R : I → Meter j) (units : Units P M d)
    (match_corrections : ∀ i, corrections (A i) = (R i).extra) :
    ((record A M d R).gross:ℝ)/d ≤
      10*↑(Fintype.card I*(Fintype.card J*(2^g*w)):ℕ)+
      2*(M:ℝ)*(Fintype.card I*(Fintype.card J*(rate C*(2^g*w))):ℕ)+
      price C.localRules*(record A M d R).extra := by
  have e := sum_le_sum (s:=univ) fun i _ => billed (A i) units
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_div] at e
  have a : (record A M d R).extra = ∑ i, corrections (A i) := by
    simp only [record,Meter.extra,Meter.join,Meter.report,match_corrections,← sum_add_distrib]
    rw [sum_comm]
  rw [a]
  simp only [record,Meter.join,Meter.report,Nat.cast_sum,Nat.cast_mul] at *
  exact e.trans_eq (by ring)

end Fleet
end Hardware

end AtgCheck.TagRoute
