import AtgCheck.TagRouteDocket
import AtgCheck.TagRouteRouting

/-! Each parent contributes an exact ledger and an actual first-child rack. The segment widths and installed link count suffice for the packing argument. -/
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

structure Carrier (C : ClockFor K) (L H g w h w' : ℕ) where
  parent : Docket C L H g w
  rack : Rack (2^g) w h w'
  count : Fintype.card rack.Link ≤ parent.result.lines.pads
  size : (∑ i, rack.segment i) ≤ parent.result.lines.horizontal

namespace Carrier
variable (A : Carrier C L H g w h w')

def report (M d : ℕ) : Totals :=
  ⟨A.parent.gross M d,A.parent.crosses M d,A.parent.short d,A.rack.enabled⟩

theorem packed (units : Units P M d) (width : (w':ℝ) ≤ P.fee*w) :
    (A.rack.enabled:ℝ)*(2*h*w':ℕ) ≤ 2*((A.parent.short d:ℝ)/d)+↑(2^g*w:ℕ) := by
  have e := A.rack.load width
  rw [Docket.short,units.flat]
  rw [Nat.cast_mul] at e
  rw [Nat.cast_mul _ w]
  refine e.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,Lines.short]
  refine add_le_add (Nat.cast_le.mpr A.size) ?_
  have t := P.fee_pos
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr A.count) (by positivity :
    0 ≤ P.fee*w)).trans_eq (by rw [Bill.padding];ring)

end Carrier

namespace Fleet
variable [Fintype J] (A : J → Carrier C L H g w h w')

def report (M d : ℕ) : Totals where
  gross := ∑ i, (A i).parent.gross M d
  cross := ∑ i, (A i).parent.crosses M d
  short := ∑ i, (A i).parent.short d
  enabled := ∑ i, (A i).rack.enabled

def corrections := ∑ i, (A i).parent.result.more

lemma join (M d : ℕ) : (report A M d).gross =
    (report A M d).cross + (report A M d).short := by
  simp [report,Docket.gross,sum_add_distrib]

lemma packed (units : Units P M d) (width : (w':ℝ) ≤ P.fee*w) :
    ((report A M d).enabled:ℝ)*(2*h*w':ℕ) ≤ 2*(((report A M d).short:ℝ)/d)+
      ↑(Fintype.card J*(2^g*w):ℕ) := by
  have e := sum_le_sum (s:=univ) fun i _ => (A i).packed units width
  rw [sum_add_distrib,← sum_mul,← mul_sum,← sum_div,sum_const,card_univ,nsmul_eq_mul] at e
  simp only [report,Nat.cast_sum,Nat.cast_mul] at *
  exact e

lemma billed (units : Units P M d) :
    ((report A M d).gross:ℝ)/d ≤ 10*↑(Fintype.card J*(2^g*w):ℕ)+
      2*(M:ℝ)*(Fintype.card J*(rate C*(2^g*w)):ℕ)+price C.localRules*corrections A := by
  have e := sum_le_sum (s:=univ) fun i _ => (A i).parent.units units
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_div] at e
  simp only [report,corrections,Nat.cast_sum,Nat.cast_mul] at *
  exact e.trans_eq (by ring)

end Fleet
end Hardware

end AtgCheck.TagRoute
