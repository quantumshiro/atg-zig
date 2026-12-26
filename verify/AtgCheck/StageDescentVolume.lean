import AtgCheck.StageDescentSchedule

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Enabled volume, physical volume and assignment bits grow separately.
An overdue delayed call is counted against the layer that created it. -/

def volume (base i : ℕ) := 8192^i * base

namespace volume
variable {base i d : ℕ}

lemma init : volume base 0 = base := by simp [volume]

lemma step (base i : ℕ) : volume base (i+1) = 8192 * volume base i := by
  unfold volume
  rw [pow_succ']
  ring

lemma monotone (base : ℕ) : Monotone (volume base) := by
  intro i j h
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

lemma lower (base i : ℕ) : base ≤ volume base i :=
  (init (base := base)).ge.trans (monotone base (Nat.zero_le i))

lemma positive (h : 0 < base) : 0 < volume base i := h.trans_le (lower _ _)

lemma previous (base i : ℕ) : ∑ j ∈ range i, volume base j ≤ volume base i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, step]
    omega

lemma cumulative (base i : ℕ) :
    ∑ j ∈ range (i+1), volume base j ≤ 2 * volume base i := by
  rw [sum_range_succ]
  have := previous base i
  omega

lemma total {f : ℕ → ℕ} (h : ∀ j < i, f j ≤ d * volume base j) :
    ∑ j ∈ range i, f j ≤ d * volume base i := by
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (previous ..)

lemma total' {f : ℕ → ℕ} (h : ∀ j ≤ i, f j ≤ d * volume base j) :
    ∑ j ∈ range (i+1), f j ≤ 2 * d * volume base i := by
  refine (sum_le_sum (fun j hj => h j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).trans ?_
  rw [← mul_sum, mul_comm 2 d, mul_assoc]
  exact Nat.mul_le_mul_left _ (cumulative ..)

lemma delayed {f : ℕ → ℕ} (h : ∀ j ≤ i, f j ≤ volume base j) :
    ∑ j ∈ range (i+1), f j ≤ 2 * volume base i := by
  exact (sum_le_sum (fun j hj => h j (Nat.lt_succ_iff.mp (mem_range.mp hj)))).trans
    (cumulative ..)

/-- At any new height, count the first children of its immediate
predecessor and every delayed verifier due there, including any one
created by that predecessor. -/
theorem enabled {U first : ℕ} {due : ℕ → ℕ} (le : U ≤ 2*volume base i)
    (hf : first ≤ 100*U) (hd : ∀ j ≤ i, due j ≤ volume base j) :
    16*(first + ∑ j ∈ range (i+1), due j) ≤ volume base (i+1) := by
  have := delayed hd
  rw [step]
  omega

theorem physical {U C first : ℕ} {due : ℕ → ℕ} (hC : 1 ≤ C) (le : U ≤ 2*volume base i)
    (hf : first ≤ C*U) (hd : ∀ j ≤ i, due j ≤ volume base j) :
    first + ∑ j ∈ range (i+1), due j ≤ C * volume base (i+1) := by
  rw [step]
  nlinarith only [delayed hd, hf, Nat.mul_le_mul_left C le,
    Nat.mul_le_mul_right (volume base i) hC]

/-- Free incidences, internal retained hardware and descriptor bits may
all be overcounted. This estimate prices the numerical precision
independently of the eventual routing precision. -/
theorem paths {start desc extra retained : ℕ} {fresh bits : ℕ → ℕ}
    (hs : start ≤ base) (hd : desc ≤ base)
    (hf : ∀ j < i, fresh j ≤ extra * volume base j)
    (hb : ∀ j < i, bits j ≤ retained * volume base j) :
    2^(start + desc + ∑ j ∈ range i, (fresh j + bits j))
      ≤ 2^((extra + retained + 2) * volume base i) := by
  apply Nat.pow_le_pow_right (by decide)
  rw [sum_add_distrib, add_mul, add_mul]
  have := total hf
  have := total hb
  have := lower base i
  omega

/-- Charge one descriptor-pair bound per layer, allowing the number of
layers to be absorbed in the exponent. -/
theorem discarded {m : ℕ → ℕ} (h : ∀ j < i, m j ≤ 2^d) :
    ∑ j ∈ range i, m j ≤ 2^(d+i) := by
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [sum_const, card_range, smul_eq_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

end volume
end AtgCheck.StageDescent
