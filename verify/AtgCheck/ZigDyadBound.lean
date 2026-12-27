import AtgCheck.ZigDyadMultiple

/-! Power-of-two characterizations of the bit-count formulas.
The specifications quantify over all candidate bounds, including
negative magnitude exponents and zero operands. -/
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

def lead (m : ℤ) : ℕ := leading 128 (m.natAbs-1)
def size (m : ℤ) : ℕ := 128 - lead m
def top (x : Pair) : ℤ := x.2 + size x.1
def ceiling (x : Pair) : Option ℤ := if x.1 = 0 then none else some (top x)
def high (x : Pair) : ℤ := max ((-x.2).toNat : ℤ) ((ceiling x).getD 0)
def heightValue (x : Pair) := (high x).toNat

lemma lead_le (m : ℤ) : lead m ≤ 128 := by
  unfold lead leading
  split <;> omega

lemma size_le (m : ℤ) : size m ≤ 128 := Nat.sub_le _ _

lemma size_iff (hm : SignedFits 128 m) (j : ℕ) :
    size m ≤ j ↔ m.natAbs ≤ 2^j := by
  unfold size lead leading
  by_cases h : m.natAbs-1 = 0
  · rw [if_pos h]
    have h1 : 0 < (2:ℕ)^j := by positivity
    omega
  have hbound := magnitude hm
  have hl : (m.natAbs-1).log2 < 128 := (Nat.log2_lt h).mpr (by omega)
  rw [if_neg h]
  have he := Nat.log2_lt (k := j) h
  omega

lemma cast_abs (m : ℤ) : |(m:ℚ)| = (m.natAbs:ℚ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma size_iff_int (hm : SignedFits 128 m) (hz : m ≠ 0) (k : ℤ) :
    (size m:ℤ) ≤ k ↔ |(m:ℚ)| ≤ (2:ℚ)^k := by
  rw [cast_abs]
  rcases lt_or_ge k 0 with h | h
  · have hl : (2:ℚ)^k < 1 := by
      simpa using (zpow_lt_zpow_iff_right₀ (by decide : (1:ℚ) < 2)).mpr h
    have hp : (1:ℚ) ≤ (m.natAbs:ℚ) := by
      exact_mod_cast (Int.natAbs_pos.mpr hz : 1 ≤ m.natAbs)
    exact iff_of_false (by omega) (hl.trans_le hp).not_ge
  have he : (2:ℚ)^k = ((2^k.toNat : ℕ) : ℚ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg h]
  rw [he,Nat.cast_le,← size_iff hm]
  omega

theorem top_iff (hx : Valid x) (hz : x.1 ≠ 0) (k : ℤ) :
    top x ≤ k ↔ |value x| ≤ (2:ℚ)^k := by
  have hs : (2:ℚ)^k = (2:ℚ)^(k-x.2) * (2:ℚ)^x.2 := by
    rw [← zpow_add₀ (by decide : (2:ℚ) ≠ 0),sub_add_cancel]
  have hp := zpow_pos (by decide : (0:ℚ) < 2) x.2
  rw [hs,value,abs_mul,abs_of_pos hp,mul_le_mul_iff_left₀ hp,← size_iff_int hx.2.1 hz]
  unfold top
  omega

lemma ceiling_iff (hx : Valid x) (j : ℕ) :
    (ceiling x).getD 0 ≤ (j:ℤ) ↔ |value x| ≤ (2:ℚ)^j := by
  by_cases hz : x.1 = 0
  · have hp : (0:ℚ) ≤ (2:ℚ)^j := by positivity
    simp [ceiling,hz,value_eq_zero.mpr hz,hp]
  rw [ceiling,if_neg hz,← zpow_natCast]
  exact top_iff hx hz j

lemma top_eq (x : Pair) : top x = x.2 + 128 - (lead x.1:ℤ) := by
  have := lead_le x.1
  unfold top size
  omega

lemma top_bound (hx : Valid x) : SignedFits 64 (top x) := by
  have h := hx.2.2
  have hs := size_le x.1
  unfold SignedFits at *
  unfold top
  omega

lemma high_bound (hx : Valid x) : 0 ≤ high x ∧ high x < 2^32 := by
  have h := hx.2.2
  have hs := size_le x.1
  unfold SignedFits at h
  unfold high ceiling top
  split <;> simp only [Option.getD_some,Option.getD_none] <;> omega

theorem height_iff (hx : Valid x) (j : ℕ) :
    heightValue x ≤ j ↔ (value x).den ≤ 2^j ∧ |value x| ≤ (2:ℚ)^j := by
  rw [heightValue,Int.toNat_le,high,max_le_iff,denominator hx.1,
    pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2),← ceiling_iff hx]
  omega

end AtgCheck.Zig.Scalar.Dyad
