import AtgCheck.ZigDyadProduct

/-! Source-level division distinguishes a zero divisor, a quotient
outside the dyadic numbers, and a dyadic quotient out of range.
Normal inputs exclude the i128 minimum divided by minus one. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

private def remainder : Term AB (I .w128) :=
  .binary (.int .rem) (.unary .mantissa s₀) (.unary .mantissa s₁)

private def ratio : Term AB (I .w128) :=
  .binary (.int .divTrunc) (.unary .mantissa s₀) (.unary .mantissa s₁)

private def finishDiv : Code D AB :=
  .ret (.binary (.normalize false) (.unary (.castI .implicit) ratio) (exps .sub))

private def checkedDiv : Code D AB :=
  .guard (.binary (.cmpI .ne) remainder (.lit 0)) (.err .nonExactDivision) finishDiv

private theorem ratio_eq (p : ℕ) (f : Links) (hx : Valid x) (hz : y.1 ≠ 0) :
    ratio.eval p f (x,y,()) = .ok (x.1.tdiv y.1) := by
  simp only [ratio,Term.eval,Ref.read,Unary.eval,ok_bind,Binary.eval,Integer.eval,if_neg hz]
  exact checked (w := .w128) (p := p) (hx.safe.tdiv y.1).fits

private theorem finishDiv_eq (p fuel : ℕ) (f : Links) (hx : Valid x) (hy : Valid y)
    (hz : y.1 ≠ 0) (hd : y.1 ∣ x.1) :
    finishDiv.result p fuel (base p fuel f) (x,y,()) = result (value x / value y) := by
  have ht := (hx.safe.tdiv y.1).fits
  rw [finishDiv,Code.result_ret,← quotient hz hd]
  exact call_normalize (Fraction.promote _ (ratio_eq _ _ hx hz) ht) (exps_sub _ _ hx hy)
    (widen128 ht).fits (exponent_diff hx.2.2 hy.2.2)

lemma signed_zero128 (p : ℕ) : signed p .w128 0 = .ok 0 :=
  checked (by change SignedFits 128 0; unfold SignedFits; decide)

private theorem checkedDiv_eq (p fuel : ℕ) (f : Links) (hx : Valid x) (hy : Valid y)
    (hz : y.1 ≠ 0) :
    checkedDiv.result p fuel (base p fuel f) (x,y,()) = division (value x) (value y) := by
  simp only [checkedDiv,Code.result_guard_error,remainder,Term.eval,Ref.read,ok_bind,
    Unary.eval,Binary.eval,Integer.eval,if_neg hz,Nat.cast_zero,signed_zero128,Cmp.eval,
    decide_eq_true_eq,division_ne hx hy hz]
  simp only [ne_eq,← Int.dvd_iff_tmod_eq_zero]
  by_cases hd : y.1 ∣ x.1
  · simp only [hd,not_true_eq_false,if_false,if_true]
    exact finishDiv_eq _ _ _ hx hy hz hd
  simp [hd]

def DivCorrect (proc : Method AB D) : Prop :=
  ∀ p fuel f (x y : Pair), Valid x → Valid y →
    proc.run p fuel (base p fuel f) (x,y,()) = division (value x) (value y)

theorem div_correct : DivCorrect div := by
  intro p fuel f x y hx hy
  change (Code.guard (.binary (.cmpI .eq) (.unary .mantissa s₁) (.lit 0))
    (.err .divisionByZero) checkedDiv).result p fuel (base p fuel f) (x,y,()) = _
  simp only [Code.result_guard_error,Term.eval,Ref.read,Unary.eval,ok_bind,Nat.cast_zero,
    signed_zero128,Binary.eval,Cmp.eval,decide_eq_true_eq]
  by_cases hz : y.1 = 0
  · rw [if_pos hz,value_eq_zero.mpr hz,division_zero]
  rw [if_neg hz,checkedDiv_eq p fuel f hx hy hz]

end AtgCheck.Zig.Scalar.Dyad
