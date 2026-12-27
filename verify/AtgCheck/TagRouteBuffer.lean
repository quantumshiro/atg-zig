import AtgCheck.TagRouteDensity

/-! Conservation at a local buffer. A returned demand is added to the outstanding bits. Catalyst credit, catalyst supply, tested links and base-code communication are booked immediately. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Buffer
open Motif
variable (A : Scope I) {d : A.D → ℕ} {i : I} {s : ℕ} {C : ℝ}

def write (d : A.D → ℕ) (i : I) :=
  ∑ j, if A.key j = Sum.inl i then d j else 0

def credit (d : A.D → ℕ) := ∑ j, d j * Sum.elim (fun _ => (0:ℝ)) id (A.key j)

lemma cap (h : ∀ j, d j ≤ k) (size : Fintype.card A.D ≤ s) (i : I) :
    write A d i ≤ s*k := by
  refine le_trans (sum_le_card_nsmul univ _ k (fun j _ => ?_)) ?_
  · split; exact h _; exact Nat.zero_le _
  rw [card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

lemma touched (u : write A d i ≠ 0) : ∃ j, A.key j = Sum.inl i ∧ d j ≠ 0 := by
  by_contra! e
  apply u
  refine sum_eq_zero fun j _ => ?_
  split
  next g => exact e j g
  exact rfl

lemma watches (u : write A d i ≠ 0) : A.watches i :=
  let ⟨j,a,_⟩ := touched A u; ⟨j,a⟩

lemma local_value (x : I → ℝ) (d : A.D → ℕ) (j : A.D) [Fintype I] :
    (∑ i, ((if A.key j = Sum.inl i then d j else 0 : ℕ):ℝ)*x i) +
      d j * Sum.elim (fun _ => (0:ℝ)) id (A.key j) = d j * A.values x j := by
  rw [Scope.values]
  cases A.key j with
  | inl i =>
    rw [Fintype.sum_eq_single i]
    · simp
    intro a e
    simp [Ne.symm e]
  | inr c => simp

variable [Fintype I]

lemma split (x : I → ℝ) (d : A.D → ℕ) :
    need x (write A d) + credit A d = need (A.values x) d := by
  simp only [need,write,credit,Nat.cast_sum,sum_mul]
  rw [sum_comm,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => local_value A x d j)

def released (M : Move A.D A.E) := write A M.consume
def returned (M : Move A.D A.E) := write A (M.supply ∘ Sum.inl)

def change (C : ℝ) (M : Move A.D A.E) := C*M.code +
  need A.ball.length (M.supply ∘ Sum.inr) + credit A (M.supply ∘ Sum.inl) -
  credit A M.consume

lemma conservation (x : I → ℝ) (M : Move A.D A.E) :
    change A C M + need x (returned A M) - need x (released A M) =
      Picture.travel A.ball (A.values x) M.supply + C*M.code - need (A.values x) M.consume := by
  have e : Picture.travel A.ball (A.values x) M.supply =
      need (A.values x) (M.supply ∘ Sum.inl) + need A.ball.length (M.supply ∘ Sum.inr) := by
    rw [Picture.travel,Fintype.sum_sum_type]
    rfl
  rw [change,returned,released,e,← split A x,← split A x M.consume]
  ring

end Buffer

end AtgCheck.TagRoute
