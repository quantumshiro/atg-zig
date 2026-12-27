import AtgCheck.ZigRationalMask

/-! A reduced rational that fits the two i128 fields and has a
power-of-two denominator always has a valid dyadic representation.
The negative error therefore needs only the non-dyadic case. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

lemma denominator_width (h : Representable q) : q.den < 2^127 := by
  have hd := h.2.2
  omega

lemma power_le {j : ℕ} (h : Representable q) (hq : q.den = 2^j) : j ≤ 126 := by
  have hd := denominator_width h
  rw [hq,Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))] at hd
  omega

lemma quotient_fits (h : SignedFits 128 n) (hd : 0 < d) : SignedFits 128 (n / d) := by
  have h1 : (1:ℤ) ≤ d := hd
  have hl := Int.mul_le_mul_of_nonpos_left (by decide : -(2:ℤ)^127 ≤ 0) h1
  have hu := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:ℤ) ≤ 2^127)
  rw [mul_one] at hl hu
  exact ⟨(Int.le_ediv_iff_mul_le hd).mpr (hl.trans h.1),
    (Int.ediv_lt_iff_lt_mul hd).mpr (h.2.trans_le hu)⟩

lemma exact_fits (h : Representable q) (he : Dyad.Exact q) : Dyad.Representable q := by
  obtain ⟨j,hq⟩ := (exact_iff_power q).mp he
  by_cases hz : q.num = 0
  · rw [Rat.num_eq_zero.mp hz]
    exact ⟨_,Dyad.zero_valid,Dyad.value_zero 0⟩
  have hw := (widen128 h.1).fits
  have ht := Dyad.nzCount hw hz
  have hj := power_le h hq
  let t := trailing 256 q.num.natAbs
  refine ⟨(q.num / 2^t,-(j:ℤ)+(t:ℤ)),?_,(Dyad.value_div q.num _ 256).trans (power_value hq)⟩
  refine ⟨Dyad.of_odd (Dyad.odd_last (abs256 hw) hz) _,quotient_fits h.1 (by positivity),?_⟩
  change SignedFits 32 (-(j:ℤ)+(t:ℤ))
  unfold SignedFits t
  omega

noncomputable def dyadicResult (a : ℚ) : Result Pair := by
  classical
  exact if Dyad.Exact a then Dyad.result a else .error (.err .notDyadic)

theorem dyadic_success {z : Pair} :
    dyadicResult q = .ok z ↔ Dyad.Valid z ∧ Dyad.value z = q := by
  classical
  rw [dyadicResult]
  split
  · exact Dyad.success
  rename_i hn
  exact iff_of_false (by nofun) (fun h => hn ⟨_,h.2⟩)

theorem dyadic_error (h : Representable q) :
    dyadicResult q = .error (.err .notDyadic) ↔ ¬Dyad.Exact q := by
  classical
  by_cases he : Dyad.Exact q
  · obtain ⟨z,hz⟩ := exact_fits h he
    rw [dyadic_success.mpr hz]
    simp [he]
  simp [dyadicResult,he]

theorem dyadic_total (h : Representable q) :
    (∃ z, dyadicResult q = .ok z ∧ Dyad.Valid z ∧ Dyad.value z = q) ∨
      (dyadicResult q = .error (.err .notDyadic) ∧ ¬ Dyad.Exact q) := by
  by_cases he : Dyad.Exact q
  · obtain ⟨z,hz⟩ := exact_fits h he
    exact .inl ⟨z,dyadic_success.mpr hz,hz⟩
  exact .inr ⟨(dyadic_error h).mpr he,he⟩

end Fraction
end AtgCheck.Zig.Scalar
