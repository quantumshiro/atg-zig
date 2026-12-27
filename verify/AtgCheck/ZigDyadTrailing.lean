import AtgCheck.ZigDyad

/-! Exact analysis of @ctz for a nonzero signed coefficient. The
arithmetic right shift removes precisely the common power of two,
including for the most-negative signed input. -/
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}
variable {bits a : ℕ}

lemma trailing_dvd (bits : ℕ) (m : ℤ) : (2:ℤ)^(trailing bits m.natAbs) ∣ m := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  change 2^(trailing bits m.natAbs) ∣ m.natAbs
  exact Nat.findGreatest_spec (P := fun t => 2^t ∣ m.natAbs) (Nat.zero_le _) (by simp)

lemma trailing_lt (h : Fits bits a) (hn : a ≠ 0) : trailing bits a < bits := by
  have hd : 2^(trailing bits a) ∣ a :=
    Nat.findGreatest_spec (P := fun t => 2^t ∣ a) (Nat.zero_le _) (by simp)
  by_contra! he
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd))

lemma odd_last (h : Fits bits m.natAbs) (hn : m ≠ 0) :
    Odd (m / 2^(trailing bits m.natAbs)) := by
  let t := trailing bits m.natAbs
  have ht : t < bits := trailing_lt h (Int.natAbs_ne_zero.mpr hn)
  have he : ¬ 2^(t+1) ∣ m.natAbs :=
    Nat.findGreatest_is_greatest (P := fun k => 2^k ∣ m.natAbs) (Nat.lt_succ_self t) ht
  rw [← Int.not_even_iff_odd,even_iff_two_dvd]
  intro hd
  have hmul : (2:ℤ)^(t+1) ∣ m := by
    rw [pow_succ]
    have h' := mul_dvd_mul_left ((2:ℤ)^t) hd
    rwa [Int.mul_ediv_cancel' (trailing_dvd bits m)] at h'
  apply he
  simpa only [Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] using
    Int.natAbs_dvd_natAbs.mpr hmul

lemma value_div (m e : ℤ) (bits : ℕ) :
    let t := trailing bits m.natAbs
    value (m / 2^t,e+t) = value (m,e) := by
  intro t
  symm
  have h := value_scale (m / 2^t) (show e ≤ e+(t:ℤ) by omega)
  rw [add_sub_cancel_left,Int.toNat_natCast,Int.ediv_mul_cancel (trailing_dvd bits m)] at h
  exact h

lemma widen32 (h : SignedFits 32 e) : SignedFits 64 e := by
  unfold SignedFits at *
  omega

lemma exponent_sum (a : SignedFits 32 e) (b : SignedFits 32 k) : SignedFits 33 (e+k) := by
  unfold SignedFits at *
  omega

lemma exponent_room (h : SignedFits 33 e) (ha : a < 256) :
    SignedFits 64 (e+(a:ℤ)) := by
  unfold SignedFits at *
  omega

lemma power_shift (bits : ℕ) (e : ℕ) (he : e ≤ bits) :
    trailing bits ((2^e : ℤ).natAbs) = e := by
  rw [Int.natAbs_pow]
  change trailing bits (2^e) = e
  refine le_antisymm ?_ (Nat.le_findGreatest (P := fun t => 2^t ∣ 2^e) he dvd_rfl)
  have hd : 2^(trailing bits (2^e)) ∣ 2^e :=
    Nat.findGreatest_spec (P := fun t => 2^t ∣ 2^e) (Nat.zero_le _) (by simp)
  by_contra! ht
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) ht).not_ge
    (Nat.le_of_dvd (by positivity) hd)

end AtgCheck.Zig.Scalar.Dyad
