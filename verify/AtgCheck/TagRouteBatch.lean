import AtgCheck.TagRouteWordBill

/-! A complete physical invoice for a simultaneous family of local replacements. Every broadcast and supply carrier is charged on its own kind of link. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

namespace Batch
variable [Fintype J] {A : J → Scope I} (F : ∀ i, Port (A i) Z P)
  (T : Pile A)

def bill (U : Rules) : Bill I Z where
  draw z := ∑ i, (F i).allocation (T.action i).consume z
  give z := ∑ i, (F i).allocation ((T.action i).supply ∘ Sum.inl) z
  take := T.take
  back := T.back
  closed := 0
  wires e := ∑ i, (F i).link (Port.bundle (A:=A i) U (T.action i)) e
  pads := 0
  low := ∑ i, (T.action i).low
  high := ∑ i, (T.action i).high

lemma unique (z : Z)
    (d : ∀ i j, (∃ a, (F i).axis a = some z) → (∃ a, (F j).axis a = some z) → i=j)
    (size : ∀ i, Fintype.card (A i).D ≤ U.r)
    (width : ∀ i a, (T.action i).consume a ≤ ⌈U.α⌉₊*w) :
    (bill F T U).draw z ≤ bank U w := by
  rw [bill,bank,mul_assoc]
  dsimp only
  by_cases e : ∃ i, (F i).allocation (T.action i).consume z ≠ 0
  · obtain ⟨i,h⟩ := e
    rw [Fintype.sum_eq_single i]
    · exact (F i).slots (size i) (width i) z
    intro j ne
    exact of_not_not fun g => ne (d j i (Port.active g) (Port.active h))
  rw [sum_eq_zero (fun i _ => of_not_not fun a => e ⟨i,a⟩)]
  exact Nat.zero_le _

variable [Fintype Z]

lemma debit (u : ∀ i, (A i).D → ℕ) :
    Bill.debit P (fun z => ∑ i, (F i).allocation (u i) z) =
      ∑ i, Buffer.credit (A i) (u i) := by
  simp only [← fun i => (F i).refund (u i),Bill.debit,Bill.axes,Nat.cast_sum,mul_sum]
  rw [sum_comm]

omit [Fintype Z] in
lemma links (U : Rules) :
    Bill.length P (bill F T U).wires =
      ∑ i, Bill.length P ((F i).link (Port.bundle (A:=A i) U (T.action i))) := by
  simp only [bill,Bill.length,need,Nat.cast_sum,sum_mul]
  rw [sum_comm]

variable [Fintype I]

lemma value (scope : ∀ i, Rules.Local (A i) q U.r U.b)
    (cost : 0 < U.b) (tree : (U.r:ℝ)*U.b ≤ U.C) (w : ℕ) :
    (bill F T U).value P q w ≤ T.cash U.C + price U*(bill F T U).more := by
  rw [Bill.value,links]
  simp only [bill,Bill.need_zero,zero_add,Bill.padding,Nat.cast_zero,mul_zero,
    zero_mul,add_zero,debit,Bill.more,Nat.cast_add,Nat.cast_sum,Pile.cash]
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a := (F i).price_le (T.action i) (scope i) cost tree
  rw [Nat.cast_add] at a
  rw [Buffer.change]
  linarith only [a]

end Batch
end Traffic

end AtgCheck.TagRoute
