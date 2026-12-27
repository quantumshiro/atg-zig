import AtgCheck.PlatformPaths

/-! Bit extraction for the finite §15 compiler. The denominator cancels
before any powers are materialized. Lower signed digits contribute a
single borrow. -/
namespace AtgCheck.Feedback.Bridge.Dyadic

def signedBit (v : ℤ) (i : ℕ) := decide (v / 2^i % 2 = 1)

theorem residue_bit (v : ℤ) {M i : ℕ} (h : i < M) :
    (v % (2:ℤ)^M).toNat.testBit i = signedBit v i := by
  have pos : 0 < (2:ℤ)^M := by positivity
  have nz := Int.emod_nonneg v pos.ne'
  have e : ((v % 2^M) / 2^i) % 2 = (v / 2^i) % 2 := by
    let q := v / 2^M
    have decomp : v % 2^M = v - 2^i * (2 * (2^(M-(i+1))*q)) := by
      have p : (2:ℤ)^M = 2^i * 2 * 2^(M-(i+1)) := by
        rw [←pow_succ,←pow_add,Nat.add_sub_of_le h]
      have t : v % 2^M + 2^M*q = v := Int.emod_add_mul_ediv ..
      rw [p] at t ⊢
      linear_combination t
    rw [decomp,Int.sub_mul_ediv_left _ _ (by positivity)]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq,signedBit,←e]
  apply decide_eq_decide.mpr
  rw [←Int.natCast_inj,Int.natCast_emod,Int.natCast_ediv,Int.toNat_of_nonneg nz]
  norm_cast

theorem position (r z : ℕ) (j v : ℤ) (i : ℕ) (hi : i < r+2*z) (lo : -(r:ℤ) ≤ j) :
    (residue r z (lift r j v)).toNat.testBit i =
      if (i:ℤ) < j+r then false else signedBit v (i-(j+r).toNat) := by
  rw [residue,residue_bit _ hi,signedBit,lift]
  let d := (j+r).toNat
  split
  next h =>
    have p : (2:ℤ)^d = 2^i * (2 * 2^(d-(i+1))) := by
      rw [←mul_assoc,←pow_succ,←pow_add,Nat.add_sub_of_le (by omega)]
    change decide ((2^d*v)/(2:ℤ)^i%2 = 1) = false
    rw [p,mul_assoc,Int.mul_ediv_cancel_left _ (by positivity),mul_assoc]
    simp
  next h =>
    have p : (2:ℤ)^i = 2^d * 2^(i-d) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [p,Int.mul_ediv_mul_of_pos _ _ (by positivity)]
    rfl

/-- A signed binary expansion splits into a high part, one signed
digit and a lower part of magnitude less than the current place.
Only the sign of the lower part affects this bit. -/
theorem borrow (v high digit low : ℤ) (i : ℕ)
    (split : v = low + 2^i * (digit + 2*high))
    (small : |low| < (2:ℤ)^i) (unit : |digit| ≤ 1) :
    signedBit v i = Bool.xor (decide (digit ≠ 0)) (decide (low < 0)) := by
  have pos : 0 < (2:ℤ)^i := by positivity
  obtain ⟨l,u⟩ := abs_lt.mp small
  have h := abs_le.mp unit
  rw [signedBit,split,Int.add_mul_ediv_left _ _ pos.ne']
  by_cases neg : low < 0
  · have q : low / 2^i = -1 := by
      have e := Int.ediv_eq_zero_of_lt (show 0 ≤ low+2^i by omega)
        (show low+2^i < 2^i by omega)
      rw [show low+2^i = low+2^i*1 by ring,Int.add_mul_ediv_left _ _ pos.ne'] at e
      omega
    rw [q]
    obtain rfl | rfl | rfl : digit = -1 ∨ digit = 0 ∨ digit = 1 := by omega
    all_goals simp [neg] <;> omega
  · rw [Int.ediv_eq_zero_of_lt (by omega) u]
    obtain rfl | rfl | rfl : digit = -1 ∨ digit = 0 ∨ digit = 1 := by omega
    all_goals simp [neg]

namespace Signed
open Finset
variable (d : ℕ → ℤ)

def lower (n : ℕ) : ℤ := ∑ k ∈ range n, 2^k*d k

def negative : ℕ → Bool
  | 0 => false
  | k+1 => if d k = 0 then negative k else decide (d k < 0)

theorem step (k : ℕ) : lower d (k+1) = lower d k + 2^k*d k := sum_range_succ ..

variable (unit : ∀ k, |d k| ≤ 1)
include unit

theorem small (n : ℕ) : |lower d n| < (2:ℤ)^n := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    rw [step,pow_succ]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_of_pos (show (0:ℤ) < 2^n by positivity)]
    have e := mul_le_mul_of_nonneg_left (unit n) (show (0:ℤ) ≤ 2^n by positivity)
    linarith

theorem sign (n : ℕ) : negative d n = decide (lower d n < 0) := by
  induction n with
  | zero => simp [lower,negative]
  | succ n ih =>
    rw [negative,step]
    have h := abs_lt.mp (small d unit n)
    have := abs_le.mp (unit n)
    obtain e | e | e : d n = -1 ∨ d n = 0 ∨ d n = 1 := by omega
    · simp [e]; omega
    · simp [e,ih]
    · simp [e]; omega

omit unit in
theorem suffix {k N : ℕ} (h : k < N) :
    ∃ q : ℤ, lower d N = lower d k + 2^k*(d k + 2*q) := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨0,by simp [step]⟩
  | succ n h ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q + 2^(n-(k+1))*d n,?_⟩
    have e : (2:ℤ)^n = 2^k*2*2^(n-(k+1)) := by
      rw [←pow_succ,←pow_add,Nat.add_sub_of_le h]
    rw [step,hq,e]
    ring

/-- Zero entries leave the borrow unchanged, so an implementation can
skip any run of missing exponents. -/
theorem extract {k N : ℕ} (h : k < N) :
    signedBit (lower d N) k = Bool.xor (decide (d k ≠ 0)) (negative d k) := by
  obtain ⟨q,eq⟩ := suffix d h
  rw [sign d unit]
  exact borrow _ q _ _ k eq (small d unit k) (unit k)

end Signed
end AtgCheck.Feedback.Bridge.Dyadic
