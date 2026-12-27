import AtgCheck.TagRoutePublic

/-! Count histories per cell. Each motif records multiplicities of letters in a fixed alphabet. The bound increases only by those count fields when arbitrary local cuts are appended. -/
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

namespace Blocks
open Histogram
variable (A : Blocks p)

def capacity := ∑ i, Fintype.card (A.label i).Letter

lemma orders {w : ℕ} (limited : ∀ i, A.n i ≤ w) :
    Fintype.card A.Choice ≤ 2^(A.capacity*Nat.clog 2 (w+1)) := by
  refine A.card.trans ?_
  have e (i : A.Site) : A.n i + 1 ≤ 2^Nat.clog 2 (w+1) :=
    (Nat.add_le_add_right (limited i) 1).trans (Nat.le_pow_clog (by decide) _)
  apply le_trans (prod_le_prod' (s:=univ) (fun i _ =>
    Nat.pow_le_pow_left (e i) (Fintype.card (A.label i).Letter)))
  rw [prod_pow_eq_pow_sum,← pow_mul,Nat.mul_comm,capacity]

end Blocks

namespace Stage
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {w : ℕ}

def size (units g cost w depth : ℕ) := units*(g+depth*cost*Nat.clog 2 (w+1))
def Limited (S : Stage p Y l) (units g cost w : ℕ) :=
  ∀ i, Fintype.card (S.Hist i) ≤ 2^(size units g cost w l)

namespace Action
variable (A : S.Action) {units g cost : ℕ}

structure Format (units cost w : ℕ) : Prop where
  capacity (i : I) (u : S.Hist i) : (A.atCell i u).op.capacity ≤ units*cost
  copies (i : I) (u : S.Hist i) : ∀ j, (A.atCell i u).op.n j ≤ w

lemma branch (b : S.Limited units g cost w) (f : A.Format units cost w) :
    A.grow.Limited units g cost w := by
  intro i
  change Fintype.card (Σ u : S.Hist i, (A.atCell i u).op.Choice) ≤ _
  rw [Fintype.card_sigma]
  have e (u : S.Hist i) :
      Fintype.card (A.atCell i u).op.Choice ≤ 2^(units*cost*Nat.clog 2 (w+1)) :=
    ((A.atCell i u).op.orders (f.copies i u)).trans (Nat.pow_le_pow_right
      (by decide) (Nat.mul_le_mul_right _ (f.capacity i u)))
  have q := sum_le_card_nsmul univ _ _ fun u _ => e u
  rw [card_univ,smul_eq_mul] at q
  refine q.trans ((Nat.mul_le_mul_right _ (b i)).trans_eq ?_)
  rw [← pow_add,size,size]
  congr 1
  ring

end Action
end Stage
end Digit

end AtgCheck.TagRoute
