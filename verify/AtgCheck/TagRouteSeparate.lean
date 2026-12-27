import AtgCheck.TagRouteDisplay

/-! Coupled numerical tests and additional public rejections commute with the cell sums. A record with no history never contributes. -/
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

def valid (ok : D.Code → Prop) (z : D.Code) :=
  (D.record z).bounded p ∧ (D.record z).accepts p ∧ ok z

def publicScale (ok : D.Code → Prop) (z : D.Code) :=
  if D.valid ok z then (2:ℚ)^(D.record z).exponent else 0

def agrees (ok : D.Code → Prop) :=
  ∀ h : S.Plan, (D.record (D.issue h)).accepts p → ok (D.issue h)

lemma correct (ok : D.Code → Prop) (a : D.agrees ok) (h : S.Plan) :
    D.publicScale ok (D.issue h) = (S.tally h).scalar p := by
  rw [← D.amount h,publicScale,valid,Meter.scalar]
  by_cases e : (D.record (D.issue h)).accepts p
  · rw [if_pos e, if_pos ⟨D.bounded h,e,a h e⟩]
  rw [if_neg e,if_neg (fun t => e t.2.1)]

lemma count : Fintype.card D.Code = 2^(Fintype.card I * (4*(l+1)*b)) := by
  change Fintype.card (I → Meter.Packet l b) = _
  rw [Fintype.card_fun,Meter.bits,← pow_mul,Nat.mul_comm]

theorem separate (ok : D.Code → Prop) (a : D.agrees ok) (x : ∀ i, Y i) :
    S.value x = ∑ z, D.publicScale ok z * ∏ i, (D.tensor z i (x i):ℚ) := by
  have t := Cell.factor D.cells (D.publicScale ok) x
  simp only [Cell.raw,Cell.grouped,Cell.data,Cell.output,Int.cast_prod] at t
  refine Eq.trans ?_ t
  refine sum_congr rfl fun h _ => ?_
  rw [term,← D.correct ok a h]
  rfl

end Stage.Display
end Digit

end AtgCheck.TagRoute
