import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AtgCheck
open Asymptotics Filter
/-- One local contraction under an arbitrary exterior sum. y can encode
all the other internal indices at fixed values of the output pins. -/
theorem eliminate_bit {Y : Type} [Fintype Y] (outside : Y → ℤ)
    (left right : Y → Bool → ℤ) (table : Y → ℤ) (shift : ℕ)
    (h : ∀ y, left y false * right y false + left y true * right y true =
       2^shift * table y) :
    (∑ y, ∑ b : Bool, outside y * (left y b * right y b)) =
       2^shift * ∑ y, outside y * table y := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.sum_bool, ← mul_add, add_comm, h]
  ring

/-- Iterated contractions with arbitrary exponents, one integer entry. -/
theorem contraction_chain (v : ℕ → ℤ) (e : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, v i = 2^(e i) * v (i+1)) :
    v 0 = 2^(∑ i ∈ Finset.range m, e i) * v m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun i hi => step i (by omega)), step m (by omega),
        Finset.sum_range_succ, pow_add, mul_assoc]

/-- Strictly decreasing natural-valued bit counts bound the length. -/
theorem stage_count (bits : ℕ → ℕ) (m : ℕ)
    (step : ∀ i < m, bits (i+1) < bits i) : bits m + m ≤ bits 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih (fun i hi => step i (by omega))
    have := step m (by omega)
    omega

/-- Include the last, unsuccessful scan. Each bit has at most 8 boundary
rows and two Boolean choices, i.e. at most 16 product summands. -/
theorem summand_bound (bits : ℕ → ℕ) (work : ℕ → ℕ) (m n : ℕ)
    (init : bits 0 < n) (step : ∀ i < m, bits (i+1) < bits i)
    (cost : ∀ i ≤ m, work i ≤ 16 * bits i) :
    ∑ i ∈ Finset.range (m+1), work i ≤ 16 * n^2 := by
  have total := stage_count bits m step
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), 16*n := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have := stage_count bits i (fun j hj => step j (by omega))
      exact (cost i hi').trans (Nat.mul_le_mul_left _ (by omega))
    _ = (m+1)*(16*n) := by simp
    _ ≤ n*(16*n) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem quadratic_summands (cost : ℕ → ℕ)
    (h : ∀ n, cost n ≤ 16*n^2) :
    (fun n => (cost n : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  apply Asymptotics.IsBigO.of_bound 16
  filter_upwards with n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h n

/-- The complete terminal stream has this many distinct assignments. -/
theorem terminal_count (r : ℕ) :
    Fintype.card (Fin r → Bool) = 2^r := by simp

/-- Summing the terminal, fully pinned tables preserves every coefficient. -/
theorem terminal_exact {P : Type} (r : ℕ) (gate : P → (Fin r → Bool) → ℤ)
    (v : P → ℤ) (h : ∀ pin, v pin = ∑ bits, gate pin bits) (e : ℕ) :
    (fun pin => 2^e * v pin) = ∑ bits, fun pin => 2^e * gate pin bits := by
  funext pin
  simp [Finset.sum_apply, h, Finset.mul_sum]

/-- The decision-tree summation bound follows from strict decrease,
the trivalent boundary, and the two values of an eliminated variable. -/
theorem planner_bigO (bits work : ℕ → ℕ → ℕ) (m : ℕ → ℕ)
    (init : ∀ n, bits n 0 ≤ n)
    (step : ∀ n i, i < m n → bits n (i+1) < bits n i)
    (cost : ∀ n i, i ≤ m n → work n i ≤ 16 * bits n i) :
    (fun n => ((∑ i ∈ Finset.range (m n+1), work n i : ℕ) : ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^2) := by
  apply Asymptotics.IsBigO.of_bound 64
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h := summand_bound (bits n) (work n) (m n) (2*n)
    (by have := init n; omega) (step n) (cost n)
  rw [show 16 * (2*n)^2 = 64 * n^2 by ring] at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h

/-- Any enumeration bijective with the residual assignments suffices.
No hypothesis on the last stage value is needed beyond its gate expansion. -/
theorem stream_exact {P I : Type} [Fintype I] (r m : ℕ)
    (order : I ≃ (Fin r → Bool)) (gate : P → (Fin r → Bool) → ℤ)
    (v : ℕ → P → ℤ) (e : ℕ → ℕ)
    (step : ∀ i < m, ∀ pin, v i pin = 2^(e i) * v (i+1) pin)
    (last : ∀ pin, v m pin = ∑ bits, gate pin bits) :
    v 0 = ∑ i, fun pin => 2^(∑ j ∈ Finset.range m, e j) * gate pin (order i) := by
  funext pin
  rw [Finset.sum_apply, contraction_chain (fun k => v k pin) e m (fun j hj => step j hj pin)]
  rw [last, Finset.mul_sum]
  exact (Equiv.sum_comp order (fun bits => 2^(∑ j ∈ Finset.range m, e j) * gate pin bits)).symm

theorem terminal_work (n r : ℕ) (cost : (Fin r → Bool) → ℕ)
    (per_term : ∀ bits, cost bits ≤ n) :
    ∑ bits, cost bits ≤ n * 2^r := by
  calc
    _ ≤ ∑ _ : Fin r → Bool, n := Finset.sum_le_sum (fun i _ => per_term i)
    _ = n * 2^r := by simp [Nat.mul_comm]

/-- Eliminate a general finite coordinate under a bijective reindexing.
The exterior factors do not read the eliminated coordinate. -/
theorem bucket_exact {K X Y D : Type} [CommSemiring K] [Fintype X] [Fintype Y]
    [Fintype D] (split : X ≃ Y × D) (outside : Y → K) (inside : Y → D → K) :
    ∑ x, outside (split x).1 * inside (split x).1 (split x).2 =
      ∑ y, outside y * ∑ d, inside y d := by
  rw [Equiv.sum_comp split (fun yd => outside yd.1 * inside yd.1 yd.2),
      Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]

/-- If V bounds the number of assignments in each bucket including
its eliminated coordinate, and F bounds the input count, the whole
contraction costs at most m*V*(F+1) plus the last product. -/
theorem bucket_bound (m V F final : ℕ) (entries dim inputs : ℕ → ℕ)
    (vol : ∀ i < m, entries i * dim i ≤ V)
    (fanin : ∀ i < m, inputs i ≤ F) :
    (∑ i ∈ Finset.range m, entries i * dim i * (inputs i + 1)) + final ≤
      m * V * (F+1) + final := by
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i ∈ Finset.range m, V * (F+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have lt := Finset.mem_range.mp hi
      exact Nat.mul_le_mul (vol i lt) (Nat.succ_le_succ (fanin i lt))
    _ = _ := by simp [Nat.mul_assoc]

/-- One exact descriptor for any number of independent copies. The
assignment may differ between copies, including on all nonrail pins. -/
theorem replicate_exact {P : Type} (R B : P → ℤ) (j T : ℕ)
    (h : ∀ pin, R pin = 2^j * B pin) (pins : Fin T → P) :
    (∏ i, R (pins i)) = 2^(j*T) * ∏ i, B (pins i) := by
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul]

theorem replicate_budget (base P scale T : ℕ) (h : base ≤ P * scale) :
    T * base ≤ T * P * scale := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

end AtgCheck
