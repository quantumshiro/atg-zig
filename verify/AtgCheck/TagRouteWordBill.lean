import AtgCheck.TagRoutePorts

/-! The actual flag and payload word of any ordered realization fits the histogram budget, with one fixed precision-independent linear bound. -/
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

namespace Port
variable {A : Scope I} {F : Port A Z P} {M : Move A.D A.E}

open Motif.Picture
variable {x : A.D → ℝ}

def rate (U : Rules) := 4 + 2*margin U.q U.s

lemma codes (T : Trial A.ball x U.h U.q U.s m L H U.C (Codes.fee U.C U.h))
    (o : T.book.Orders n) :
    (∑ i, (2 + Book.width (Codes.fee U.C U.h) U.q U.s m (o i).1)) ≤
      words (A:=A) U (T.record o) := by
  refine le_trans (sum_le_sum (s:=univ) (fun i _ =>
    Book.charge (s:=U.s) (ρ:=Codes.fee U.C U.h) T.book (o i) T.positive)) ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n,
    ← mul_sum,sum_add_distrib]
  change _ ≤ Codes.base m (Codes.fee U.C U.h)*n + margin U.q U.s*
    (T.book.lowWidth (Histogram.counts o)+T.book.highWidth (Histogram.counts o))
  rw [(Book.orders o).2.1,(Book.orders o).2.2.1]

lemma small (v : U.Valid D)
    (T : Trial A.ball x U.h U.q U.s m L H U.C (Codes.fee U.C U.h))
    (o : T.book.Orders n) :
    words (A:=A) U (T.record o) ≤ rate U*(U.q*m*n) := by
  have a : Codes.base m (Codes.fee U.C U.h) ≤ 4*m := by
    have f := Codes.room (Codes.fee_pos v.tree v.ticks) m
    have b : (1:ℝ) ≤ m := by exact_mod_cast T.ready.power
    have d := mul_le_of_le_one_left (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      (Codes.fee_le v.tree v.ticks)
    exact_mod_cast (show (Codes.base m (Codes.fee U.C U.h):ℝ) ≤ 4*m by linarith)
  have c : Codes.base m (Codes.fee U.C U.h)*n ≤ 4*(U.q*m*n) :=
    (Nat.mul_le_mul_right _ a).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ v.quantum)))
  have d := Book.low_high o
  change Codes.base m (Codes.fee U.C U.h)*n + margin U.q U.s*
    (T.book.lowWidth (Histogram.counts o)+T.book.highWidth (Histogram.counts o)) ≤ _
  rw [rate,add_mul,show 2*margin U.q U.s*(U.q*m*n) =
    margin U.q U.s*((U.q*m*n)+(U.q*m*n)) by ring]
  exact Nat.add_le_add c (Nat.mul_le_mul_left _ (Nat.add_le_add d.1 d.2))

lemma price_le (F : Port A Z P) (M : Move A.D A.E)
    (scope : Rules.Local A q U.r U.b)
    (cost : 0 < U.b) (tree : (U.r:ℝ)*U.b ≤ U.C) :
    Bill.length P (F.link (bundle (A:=A) U M)) ≤
      need A.ball.length (M.supply ∘ Sum.inr) + U.C*M.code +
        price U*↑(M.low+M.high : ℕ) := by
  have d := Motif.tree (B:=A.ball) scope.links scope.costs cost.le univ (words (A:=A) U M)
  rw [F.travel]
  have b := d.trans (mul_le_mul_of_nonneg_right tree (Nat.cast_nonneg _))
  simp only [need,bundle,Nat.cast_add,add_mul,sum_add_distrib,Function.comp_apply]
  rw [add_assoc _ (U.C*_)]
  refine add_le_add le_rfl ?_
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => mul_comm ..)) (b.trans_eq ?_)
  rw [words,price,Nat.cast_add,Nat.cast_mul,Nat.cast_add]
  ring

end Port
end Traffic

end AtgCheck.TagRoute
