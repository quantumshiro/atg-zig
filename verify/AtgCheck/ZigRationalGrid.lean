import AtgCheck.ZigRationalRound

/-! Integer divisibility criteria for grid membership, valid for any
radix at least two. In the negative-exponent case each iteration must
divide by a gcd, since the radix need not be prime. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {radix a b k i j : ℕ} {e : ℤ}

lemma multiple_zero (h : 2 ≤ radix) (e : ℤ) : Multiple 0 radix e :=
  ⟨h,0,by simp⟩

lemma nat_dvd (a : ℕ) (z : ℤ) : a ∣ z.natAbs ↔ (a:ℤ) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

lemma positive_multiple (q : ℚ) (h : 2 ≤ radix) (he : 0 ≤ e) :
    Multiple q radix e ↔ q.den = 1 ∧ radix^e.toNat ∣ q.num.natAbs := by
  have cast : ∀ z : ℤ, (z:ℚ) * (radix:ℚ)^e = ((z*(radix^e.toNat:ℕ):ℤ):ℚ) := by
    intro z
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow,← zpow_natCast,Int.toNat_of_nonneg he]
  rw [nat_dvd]
  constructor
  · rintro ⟨_,z,hz⟩
    rw [cast] at hz
    rw [hz,Rat.den_intCast,Rat.num_intCast]
    exact ⟨rfl,dvd_mul_left _ _⟩
  rintro ⟨hd,z,hz⟩
  refine ⟨h,z,?_⟩
  rw [cast,mul_comm z,← hz,(Rat.den_eq_one_iff q).mp hd]

lemma negative_multiple (q : ℚ) (h : 2 ≤ radix) (he : e < 0) :
    Multiple q radix e ↔ q.den ∣ radix^e.natAbs := by
  have cast : ∀ z : ℤ, (z:ℚ) * (radix:ℚ)^e = Rat.divInt z (radix^e.natAbs:ℕ) := by
    intro z
    rw [Rat.divInt_eq_div,Int.cast_natCast,Nat.cast_pow,← zpow_natCast,
      Int.ofNat_natAbs_of_nonpos he.le,zpow_neg,div_inv_eq_mul]
  constructor
  · rintro ⟨_,z,hz⟩
    rw [cast] at hz
    have he' := Rat.den_dvd z (radix^e.natAbs:ℕ)
    rw [← hz] at he'
    exact_mod_cast he'
  intro hd
  obtain ⟨a,ha⟩ := hd
  have hpos : 0 < radix^e.natAbs := pow_pos (by omega) _
  have ha' : a ≠ 0 := by intro hz; rw [ha,hz,mul_zero] at hpos; omega
  refine ⟨h,q.num * (a:ℤ),?_⟩
  rw [cast,ha,Rat.divInt_eq_div,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast ha' : (a:ℚ) ≠ 0),Rat.num_div_den]

theorem cancel_iff (ha : 0 < a) (b k : ℕ) :
    a ∣ b^(k+1) ↔ a / Nat.gcd a b ∣ b^k := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  have hl := Nat.gcd_dvd_left a b
  have hr := Nat.gcd_dvd_right a b
  have hc := Nat.coprime_div_gcd_div_gcd hp
  have eq : a ∣ b^(k+1) ↔ a / Nat.gcd a b ∣ b / Nat.gcd a b * b^k := by
    rw [Nat.div_dvd_iff_dvd_mul hl hp,← mul_assoc,Nat.mul_div_cancel' hr,pow_succ']
  exact eq.trans ⟨fun h => hc.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩

lemma coprime_failure (hne : a ≠ 1) (hg : Nat.gcd a b = 1) (k : ℕ) : ¬ a ∣ b^k :=
  fun h => hne (((show Nat.Coprime a b from hg).pow_right k).eq_one_of_dvd h)

lemma shrink_width (h : Fits (k+1) a) (hb : 2 ≤ b) : Fits k (a / b) := by
  unfold Fits at *
  rw [pow_succ] at h
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    (h.trans_le (Nat.mul_le_mul_left _ hb))

lemma quotient_pos (ha : 0 < a) (hb : 2 ≤ b) (hd : b ∣ a) : 0 < a / b :=
  Nat.div_pos (Nat.le_of_dvd ha hd) (by omega)

end Fraction
end AtgCheck.Zig.Scalar
