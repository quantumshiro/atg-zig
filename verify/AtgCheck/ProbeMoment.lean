import AtgCheck.ProbeOffsets

/-! The moment generating function for the number of forbidden entries in a string. All counts and tail estimates here are exact integers. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

abbrev String (D n : ℕ) := Fin (2*n) → Fin D

def bits (f : String D n) (s : Finset (Fin D)) := univ.filter (fun i => f i ∈ s)

def many (n : ℕ) (s : Finset (Fin D)) :=
  univ.filter fun f : String D n => n ≤ (bits f s).card

def weight (s : Finset (Fin D)) (u : Fin D) := if u ∈ s then 3 else (1:ℕ)

lemma local_sum (s : Finset (Fin D)) : ∑ u, weight s u = D+2*s.card := by
  have w (u : Fin D) : weight s u = 1 + if u ∈ s then 2 else 0 := by
    unfold weight; split <;> rfl
  simp only [w,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_one,mul_comm s.card]

lemma product (s : Finset (Fin D)) (f : String D n) :
    ∏ i, weight s (f i) = 3^(bits f s).card := by
  rw [bits,← prod_const,prod_filter]
  rfl

lemma moment (n : ℕ) (s : Finset (Fin D)) :
    ∑ f : String D n, 3^(bits f s).card = (D+2*s.card)^(2*n) := by
  simp only [← product,← Fintype.prod_sum,local_sum,prod_const,card_univ,Fintype.card_fin]

lemma tail (n : ℕ) {s : Finset (Fin D)} (h : 4*s.card ≤ D) :
    4^n * (many n s).card ≤ 3^n * D^(2*n) := by
  have le : (many n s).card * 3^n ≤ (D+2*s.card)^(2*n) := by
    rw [← moment]
    exact le_trans (card_nsmul_le_sum _ _ _ (fun _ t =>
      Nat.pow_le_pow_right (by decide : 0 < 3) (mem_filter.mp t).2))
      (sum_le_sum_of_subset (subset_univ _))
  have w : 2 * (D+2*s.card) ≤ 3*D := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^n by positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ le).trans ?_
  have z := Nat.pow_le_pow_left w (2*n)
  rw [mul_pow,mul_pow,pow_mul 2,pow_mul 3] at z
  exact z.trans_eq (by rw [← pow_mul,show 2*n=n+n by omega,pow_add];ring)

def span (r : ℕ) := 16*(r+1)

lemma fast (e : D = 2^r) : 2 * D^4 * 3^span r < 4^span r := by
  have m : 2 * D^4 ≤ (2^5)^(r+1) := by
    rw [e,← pow_mul,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z : 2^5 * 3^16 < 4^16 := by decide
  rw [span,pow_mul 3,pow_mul 4]
  exact (Nat.mul_le_mul_right _ m).trans_lt
    (by rw [← mul_pow];exact Nat.pow_lt_pow_left z (by omega))

lemma failure {s : Finset (Fin D)} (e : D = 2^r) (h : 4*s.card ≤ D) :
    2 * D^4 * (many (span r) s).card < D^(2*span r) := by
  have p : 0 < D := by rw [e];positivity
  apply Nat.lt_of_mul_lt_mul_left _ (a:=4^span r)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (tail _ h)).trans_lt ?_
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (fast e) (by positivity)

end Masks

end AtgCheck.Probe
