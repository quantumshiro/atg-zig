import AtgCheck.TagRouteTrace

/-! Routing a local move. Orders occupy equal-length bundles on the connected core, with zero padding where a correction payload is shorter than its allowance. -/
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

structure Port (A : Scope I) (Z : Type) (P : Params) where
  axis : A.D → Option Z
  kind : A.E → Kind
  label : ∀ i, Sum.elim (fun _ => (0:ℝ)) id (A.key i) =
    (axis i).elim 0 (fun _ => 2*P.M)
  weight : ∀ i, A.ball.length i = Kind.cost P.M (kind i)

namespace Port
variable {A : Scope I} {F : Port A Z P} {M : Move A.D A.E}

def allocation (F : Port A Z P) (u : A.D → ℕ) := fun z =>
  ∑ i, if F.axis i = some z then u i else 0

def link (F : Port A Z P) (u : A.E → ℕ) := fun k =>
  ∑ i, if F.kind i = k then u i else 0

def words (U : Rules) (M : Move A.D A.E) :=
  M.code + Picture.margin U.q U.s * (M.low+M.high)

def bundle (U : Rules) (M : Move A.D A.E) :=
  fun i => M.supply (.inr i) + words (A:=A) U M

lemma refund [Fintype Z] (F : Port A Z P) (u : A.D → ℕ) :
    Bill.debit P (F.allocation u) = Buffer.credit A u := by
  simp only [Bill.debit,Bill.axes,allocation,Buffer.credit,F.label,
    Nat.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases F.axis i with
  | none => simp
  | some z =>
    rw [Fintype.sum_eq_single z]
    · simp [mul_comm]
    intro y hy
    simp [Ne.symm hy]

lemma travel (F : Port A Z P) (u : A.E → ℕ) :
    Bill.length P (F.link u) = need A.ball.length u := by
  simp only [Bill.length,link,need,Nat.cast_sum,sum_mul,F.weight]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (F.kind i)]
  · simp
  intro y hy
  simp [Ne.symm hy]

lemma slots (F : Port A Z P) (small : Fintype.card A.D ≤ n) {u : A.D → ℕ}
    (hu : ∀ i, u i ≤ w) (z : Z) :
    F.allocation u z ≤ n*w := by
  refine le_trans (sum_le_card_nsmul univ _ w (fun i _ => ?_)) ?_
  · split; exact hu _; exact Nat.zero_le _
  rw [card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

lemma active {u : A.D → ℕ} {z : Z} (a : F.allocation u z ≠ 0) :
    ∃ i, F.axis i = some z := by
  by_contra! b
  exact a (sum_eq_zero (fun i _ => if_neg (b i)))

end Port
end Traffic

end AtgCheck.TagRoute
