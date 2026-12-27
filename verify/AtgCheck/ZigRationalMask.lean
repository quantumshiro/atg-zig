import AtgCheck.ZigDyadToRational
import AtgCheck.ZigRationalGridKernel

/-! Two source-level bit tests. One recognizes powers of two in a
positive i128 denominator. The other reads parity from an arbitrary
signed i256 quotient in two's-complement representation. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

theorem single_bit {a : ℕ} (ha : 0 < a) :
    (a &&& (a-1)) = 0 ↔ ∃ i : ℕ, a = 2^i := by
  constructor
  · intro h
    have lo := Nat.log2_self_le ha.ne'
    have hi := Nat.lt_log2_self (n := a)
    refine ⟨a.log2,?_⟩
    by_contra hn
    have hn' := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi
    have hp := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (show 2^a.log2 ≤ a-1 by omega) ((Nat.sub_le a 1).trans_lt hi)
    have bit := Nat.testBit_and a (a-1) a.log2
    rw [h,Nat.zero_testBit,hn',hp] at bit
    contradiction
  rintro ⟨i,rfl⟩
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]

theorem bitAnd_left {a b : ℕ} (ha : a < 2^127) (hb : b < 2^127) :
    bitAnd 128 a b = ((a &&& b : ℕ):ℤ) := by
  have la : (a:ℤ) < ((2^128:ℕ):ℤ) := by omega
  have lb : (b:ℤ) < ((2^128:ℕ):ℤ) := by omega
  have fit : SignedFits 128 ((a &&& b : ℕ):ℤ) := by
    have h := Nat.and_le_left (n := a) (m := b)
    unfold SignedFits
    omega
  unfold bitAnd
  dsimp only
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) la,Int.emod_eq_of_lt (Int.natCast_nonneg _) lb,
    Int.toNat_natCast,Int.toNat_natCast,bmod_eq (by decide) fit]

theorem bitAnd_one (n : ℤ) : bitAnd 256 n 1 = n % 2 := by
  have h : (1:ℤ) < ((2^256:ℕ):ℤ) := by decide
  have e : (2:ℤ) ∣ ((2^256:ℕ):ℤ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_pow_self _ (by decide)
  have t := Int.emod_nonneg n (show ((2^256:ℕ):ℤ) ≠ 0 by decide)
  have s : SignedFits 256 (n%2) := by unfold SignedFits; omega
  unfold bitAnd
  dsimp only
  rw [Int.emod_eq_of_lt (by decide) h]
  change Int.bmod (((n % ((2^256:ℕ):ℤ)).toNat &&& 1 : ℕ):ℤ) (2^256) = _
  rw [Nat.and_one_is_mod,Int.natCast_emod,Int.toNat_of_nonneg t]
  change Int.bmod (n % ((2^256:ℕ):ℤ) % 2) (2^256) = _
  rw [Int.emod_emod_of_dvd n e,
    bmod_eq (by decide) s]

lemma power_value {j : ℕ} (hq : q.den = 2^j) :
    Dyad.value (q.num,-(j:ℤ)) = q := by
  have hd : (q.den:ℤ) = 2^j := by rw [hq,Nat.cast_pow,Nat.cast_ofNat]
  rw [Dyad.value_nonpos _ (by omega),neg_neg,Int.toNat_natCast,← hd,recombine]

theorem exact_iff_power (q : ℚ) : Dyad.Exact q ↔ ∃ j : ℕ, q.den = 2^j := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Dyad.exists_normal h
    exact ⟨_,Dyad.denominator hx⟩
  rintro ⟨j,hq⟩
  exact ⟨_,power_value hq⟩

theorem bit_criterion (q : ℚ) : (q.den &&& (q.den-1)) = 0 ↔ Dyad.Exact q :=
  (single_bit q.den_pos).trans (exact_iff_power q).symm

end Fraction
end AtgCheck.Zig.Scalar
