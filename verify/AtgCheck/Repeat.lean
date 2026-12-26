import AtgCheck.Sparse

/-!
## Repeating a block with both kinds of error

First expand into integral layers. Large total exponents can be removed
by divisibility before opening any of the layers. On the other terms a
large number of exceptional positions gives a uniform absolute bound.
This separates the two tests even when individual coefficients are huge.
-/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats Sparse
open scoped Classical
variable {I J X B : Type} [Fintype I] [Fintype J] {h k t : ℕ}

structure Layers (u : X → ℚ) (w : I → X → ℚ) (J : Type) [Fintype J] (k h : ℕ) where
  d : J → ℕ
  a : J → X → ℚ
  c : J → I → ℚ
  e : J → X → ℚ
  whole : ∀ j x, ∃ z : ℤ, a j x = z
  total : ∀ x, u x = ∑ j, 2^d j * a j x
  split : ∀ j x, a j x = e j x + ∑ i, c j i * w i x
  good : ∀ j i x, |c j i * w i x| ≤ (2:ℚ)^h
  err : ∀ j x, |e j x| ≤ (2:ℚ)^((h:ℤ)+d j-k)

lemma word_log (I B : Type) [Fintype I] [Fintype B] (hi : Fintype.card I ≤ 2^h) :
    Nat.clog 2 (Nat.card (B → I)) ≤ h * Fintype.card B := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun]
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_mul]
  exact Nat.pow_le_pow_left hi _

namespace Layers
variable {u : X → ℚ} {w : I → X → ℚ}
  (L : Layers u w J k h)

def piece (j : J) (x : X) (s : Option I) : ℚ :=
  s.elim (L.e j x) (fun i => L.c j i * w i x)

lemma pieces (j : J) (x : X) : L.a j x = ∑ s, L.piece j x s := by
  rw [Fintype.sum_option]
  exact L.split j x

lemma piece_le (j : J) (x : X) (s : Option I) :
    |L.piece j x s| ≤ (2:ℚ)^((h:ℤ)+L.d j-k*miss s) := by
  cases s with
  | none => simpa only [piece, Option.elim_none, miss, Nat.cast_one, mul_one] using L.err j x
  | some i =>
    refine (L.good j i x).trans ?_
    rw [← zpow_natCast]
    apply pow2_zmono
    simp [miss]

variable [Fintype B] [Fintype X] {f : (B → X) → ℚ}

omit [Fintype X] in
lemma tail (hk : 20*h*t ≤ k) (r : B → J)
    (hr : ∑ i, L.d (r i) < 5 * (h*Fintype.card B))
    (s : B → Option I) (hs : ¬ rare t s)
    (hf : ∀ x, Coeff (h*Fintype.card B) (f x)) (x : B → X) :
    |2^(∑ i, L.d (r i)) * (f x * ∏ j, L.piece (r j) (x j) (s j))| ≤
      (2:ℚ)^(-7*((h*Fintype.card B : ℕ) : ℤ)) := by
  have big : 20 * (h*Fintype.card B) ≤ k * ∑ j, miss (s j) := by
    have hs' := (not_le.mp (show ¬ t * (∑ j, miss (s j)) ≤ Fintype.card B from hs)).le
    calc
      _ = 20*h*Fintype.card B := by ring
      _ ≤ 20*h*(t*∑ j, miss (s j)) := Nat.mul_le_mul_left _ hs'
      _ = 20*h*t*∑ j, miss (s j) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_pos (by positivity : (0:ℚ) < 2^(∑ i, L.d (r i)))]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (hf x).bound (Finset.prod_le_prod (fun j _ => abs_nonneg _)
      (fun j _ => L.piece_le (r j) (x j) (s j))) (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [prod_two, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  apply pow2_zmono
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm (Fintype.card B : ℤ), ← Nat.cast_mul, ← Nat.cast_sum,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_mul]
  omega

lemma high (r : B → J) (hr : 5*(h*Fintype.card B) ≤ ∑ i, L.d (r i))
    (hf : ∀ x, Coeff (h*Fintype.card B) (f x)) :
    Near (5*(h*Fintype.card B))
      (2^(∑ i, L.d (r i)) * ∑ x, f x * ∏ i, L.a (r i) (x i)) 0 := by
  choose z ez using L.whole
  choose g eg using fun x => (hf x).whole
  apply Near.divisible
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hr
  exact ⟨2^l * ∑ x, g x * ∏ i, z (r i) (x i), by simp [hl, ez, eg, pow_add, mul_assoc]⟩

lemma low (hx : Fintype.card X ≤ 2^h) (hi : Fintype.card (Option I) ≤ 2^h) (hk : 20*h*t ≤ k)
    (r : B → J) (hr : ∑ i, L.d (r i) < 5*(h*Fintype.card B))
    (hf : ∀ x, Coeff (h*Fintype.card B) (f x))
    (kill : ∀ v : Word t B I X, ∑ x, f x * vector w v x = 0) :
    Near (5*(h*Fintype.card B))
      (2^(∑ i, L.d (r i)) * ∑ x, f x * ∏ i, L.a (r i) (x i)) 0 := by
  simp_rw [L.pieces, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [show (0:ℚ) = ∑ _s : B → Option I, (0:ℚ) by simp]
  refine Near.sum (m := 6*(h*Fintype.card B)) (fun s => ?_) (by have := word_log _ B hi; omega)
  by_cases hs : rare t s
  · rw [← Finset.mul_sum, show (∑ x, f x * ∏ i, L.piece (r i) (x i) (s i)) = 0 from
      vanish kill s hs (fun i => L.c (r i)) (fun i => L.e (r i)), mul_zero]
  apply Near.small
  rw [sub_zero]
  exact abs_sum_bits_int (L.tail hk r hr s hs hf) (by have := word_log _ B hx; omega)

include L in
theorem test (hh : 0 < h) (hk : 20*h*t ≤ k) (hu : ∀ x, Coeff h (u x))
    (hx : Fintype.card X ≤ 2^h) (hi : Fintype.card (Option I) ≤ 2^h)
    (hj : Fintype.card J ≤ 2^h) (B : Type) [Fintype B] [Nonempty B] :
    Stamp.Test (h*Fintype.card B) (vector (t := t) (B := B) w)
      (fun x => ∏ i, u (x i)) := by
  intro f hf kill
  let b := h * Fintype.card B
  have hb : 0 < b := Nat.mul_pos hh Fintype.card_pos
  apply Comparison.integral_near_zero (h := 3*b)
  · apply Coeff.sum (m := 2*b)
    · intro x
      have ht : Coeff b (∏ i, u (x i)) := by
        simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, b] using
          Coeff.prod (b := fun _ : B => h) (fun i => hu (x i))
      exact ((hf x).mul ht).mono (show b+b ≤ 2*b by omega)
    have hc : Nat.clog 2 (Nat.card (B → X)) ≤ b := word_log _ B hx
    omega
  unfold dotProduct
  simp_rw [L.total, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.mul_sum, mul_left_comm (f _) ((2:ℚ)^_)]
  rw [Finset.sum_comm]
  have hc : Nat.clog 2 (Nat.card (B → J)) ≤ b := word_log _ B hj
  have hn := Near.sum (n := 3*b+1) (fun r : B → J =>
    (le_or_gt (5*b) (∑ i, L.d (r i))).elim (fun h' => L.high r h' hf)
      (fun h' => L.low hx hi hk r h' hf kill)) (by change 3*b+1+_ ≤ 5*b; omega)
  simpa only [Finset.mul_sum, Finset.sum_const_zero] using hn

end Layers
end AtgCheck.Paper
