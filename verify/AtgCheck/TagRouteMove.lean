import AtgCheck.TagRouteOrders

/-! The common contract for a local replacement of any histogram. Its normalization k is bits per selected demand. Only the base code width is included here. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

structure Move (D E : Type) where
  consume : D → ℕ
  supply : D ⊕ E → ℕ
  code : ℕ
  low : ℕ
  high : ℕ

def need [Fintype D] (x : D → ℝ) (u : D → ℕ) := ∑ i, u i * x i

structure Saves [Fintype D] [Fintype E] (M : Move D E) (B : Ball X D E)
    (x : D → ℝ) (h s k : ℕ) (C : ℝ) : Prop where
  width : ∀ i, M.consume i ≤ k
  supply : ∀ i, M.supply i ≤ s*k
  needed : ∀ i, M.consume i ≠ 0 → 1/(h:ℝ) ≤ x i
  drop : Picture.travel B x M.supply + C*M.code + k/(2*(h:ℝ)) ≤ need x M.consume
  low : M.low ≤ k
  high : M.high ≤ k

namespace Picture.Book
open Histogram
variable [Fintype D] [Fintype E] [Fintype X]
  {T : Picture D E} {m s L H : ℕ} {C : ℝ} {G : T.Book q m}

def record (G : T.Book q m) (ρ : ℝ) (n : ℕ) (c : G.Token → ℕ) : Move D E :=
  ⟨fun i => T.release (q*m*n) i, G.widths c, Codes.base m ρ*n, G.lowWidth c, G.highWidth c⟩

omit [Fintype D] [Fintype X] [Fintype E] in
lemma low_high (w : G.Orders n) :
    G.lowWidth (counts w) ≤ q*m*n ∧ G.highWidth (counts w) ≤ q*m*n := by
  rw [(orders w).2.1,(orders w).2.2.1]
  have k : (∑ _ : Fin n, q*m) = q*m*n := by simp [mul_comm]
  constructor <;> refine (sum_le_sum (fun i _ => ?_)).trans_eq k
  · rw [chargeLo]; split <;> omega
  rw [chargeHi]; split <;> omega

omit [Fintype X] in
lemma travel_eq (w : G.Orders n) (x : D → ℝ) (B : Ball X D E) :
    Picture.travel B x (G.widths (counts w)) =
      ∑ j, Picture.travel B x (G.wires (w j)) := by
  simp only [(orders w).1,Picture.travel,Nat.cast_sum,sum_mul]
  rw [sum_comm]

theorem Sound.saves (ok : G.Sound B s L H ρ) (f : T.Failed B h)
    (u : T.Fits h B x) (room : T.Room q s) (hq : 0 < q)
    (fee : C*Codes.base m ρ ≤ m/(2*(h:ℝ))) (w : G.Orders n) :
    Saves (G.record ρ n (counts w)) B x h s (q*m*n) C := by
  refine ⟨T.release_le _,?_,?_,?_,(low_high w).1,(low_high w).2⟩
  · intro i
    change G.widths (counts w) i ≤ _
    rw [(orders w).1]
    have a (j : Fin n) : G.wires (w j) i ≤ q*s*m :=
      (ok.size (w j) i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room.cost))
    refine le_trans (sum_le_card_nsmul univ _ _ (fun j _ => a j)) ?_
    rw [card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro i d
    change T.release (q*m*n) i ≠ 0 at d
    exact billed u f.pos (of_not_not (fun a => d (if_neg a)))
  · have a := sum_le_sum (s:=univ) (fun i _ => ok.paid f u room hq fee (w i))
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,← travel_eq,value_eq] at a
    change Picture.travel B x (G.widths (counts w)) + C*↑(Codes.base m ρ*n)+_ ≤
      T.value (q*m*n) x
    rw [value_eq]
    push_cast
    rw [show (q:ℝ)*m*n/(2*h) = n*((q:ℝ)*m/(2*h)) by ring]
    linarith only [a]

end Picture.Book
end Motif

end AtgCheck.TagRoute
