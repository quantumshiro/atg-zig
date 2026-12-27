import AtgCheck.ZigDyadHeight

/-! Exact representability of a canonical dyadic as a reduced
fraction. The negative boundary is -126. The positive boundary
permits exponent 127 and coefficient -1, the i128 minimum. -/
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

theorem exponent_too_large (hx : Normal x) (h : x.2 > 127 ∨ x.2 < -126) :
    Fraction.result (value x) = .error (.err .overflow) := by
  apply if_neg
  intro fit
  rcases h with h | h
  · have hz : x.1 ≠ 0 := fun ha => by have := hx.zero ha; omega
    have hf := magnitude fit.1
    change (value (x.1,x.2)).num.natAbs ≤ 2^127 at hf
    rw [value_nonneg _ (show 0 ≤ x.2 by omega),Rat.num_intCast] at hf
    have hs := scaled_large hz (k := 0) (by omega)
    simp only [scaled,sub_zero] at hs
    omega
  have hd := fit.2.2
  rw [denominator hx] at hd
  have hs := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 127 ≤ (-x.2).toNat by omega)
  omega

lemma power_fits {j : ℕ} (h : j ≤ 126) : SignedFits 128 (2^j) := by
  apply Safe.fits
  unfold Safe
  rw [Int.natAbs_pow]
  exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega)

theorem fraction_negative (hx : Valid x) (h : x.2 < 0) (hl : -126 ≤ x.2) :
    Fraction.result (value x) = .ok (x.1,2^(-x.2).toNat) := by
  have hp := power_fits (show (-x.2).toNat ≤ 126 by omega)
  have he : Fraction.pair (value x) = (x.1,2^(-x.2).toNat) := by
    change Fraction.pair (value (x.1,x.2)) = _
    rw [value_nonpos _ h.le,odd_fraction (neg_odd hx.1 h)]
  apply (Fraction.success _ _).mpr
  refine ⟨?_,he.symm⟩
  change SignedFits 128 (Fraction.pair (value x)).1 ∧ SignedFits 128 (Fraction.pair (value x)).2
  rw [he]
  exact ⟨hx.2.1,hp⟩

theorem integer_eq (p fuel : ℕ) (f : Links) (m : ℤ) :
    (signed p .w128 m (.err .overflow) >>= (Fraction.foundations p fuel f).int) =
      Fraction.result (m:ℚ) := by
  by_cases hm : SignedFits 128 m
  · rw [checked (p := p) (w := .w128) hm (.err .overflow),ok_bind]
    have h := Fraction.int_correct p fuel f m hm
    exact h.1.trans ((Fraction.success _ _).mpr ⟨h.2,rfl⟩).symm
  rw [overflow (p := p) (w := .w128) hm (.err .overflow),err_bind,Fraction.result,
    if_neg (fun h => hm (by simpa using h.1))]

lemma product_pow {j : ℕ} (h : SignedFits 128 m) (hj : j ≤ 127) :
    Safe 256 (m * 2^j) := by
  unfold Safe
  rw [Int.natAbs_mul,Int.natAbs_pow]
  exact (Nat.mul_le_mul (magnitude h)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj)).trans_lt (by decide)

end AtgCheck.Zig.Scalar.Dyad
