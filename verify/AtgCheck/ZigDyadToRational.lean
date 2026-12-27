import AtgCheck.ZigDyadConversion

/-! The source conversion checks the exponent before any negation
or shift. The public theorem gives the exact canonical fraction, or
Overflow if and only if the rational fields cannot encode it. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

private def outside : Term A B :=
  .or (.binary (.cmpI .gt) (.unary .exponent s₀) (.lit 127))
    (.binary (.cmpI .lt) (.unary .exponent s₀) (.unary .neg (.lit 126)))

private def denominatorShift : Term A (I .w128) :=
  .binary .shl (.unary (.castI (u := .w128) .asTy) (.lit 1))
    (.unary (.toU .intCast) (.unary .neg (.unary .exponent s₀)))

private def negative : Term A Q := .binary (.fraction false) (.unary .mantissa s₀) denominatorShift

private def numeratorShift : Term A (I .w256) :=
  .binary .shl (.unary (.castI (v := .w256) .asTy) (.unary .mantissa s₀))
    (.unary (.toU .intCast) (.unary .exponent s₀))

private def integer : Code Q A :=
  .ret (.unary .rationalInt (.unary (.castI .checked) numeratorShift))

private def convert : Code Q A :=
  .guard (.binary (.cmpI .lt) (.unary .exponent s₀) (.lit 0)) (.ret negative) integer

private theorem outside_eq (p : ℕ) (f : Links) (x : Pair) :
    outside.eval p f (x,()) = .ok (decide (x.2 > 127 ∨ x.2 < -126)) := by
  have a : signed p .w32 127 = .ok 127 :=
    checked (by change SignedFits 32 127; unfold SignedFits; decide)
  have b : signed p .w32 126 = .ok 126 :=
    checked (by change SignedFits 32 126; unfold SignedFits; decide)
  have c : signed p .w32 (-126) = .ok (-126) :=
    checked (by change SignedFits 32 (-126); unfold SignedFits; decide)
  by_cases h : x.2 > 127 <;>
    simp [outside,Term.eval,Unary.eval,Ref.read,ok_bind,Binary.eval,Cmp.eval,a,b,c,h]
  rfl

private theorem denominatorShift_eq (p : ℕ) (f : Links) (h : x.2 < 0) (hl : -126 ≤ x.2) :
    denominatorShift.eval p f (x,()) = .ok (2^(-x.2).toNat) := by
  have ho : signed p .w128 1 = .ok 1 :=
    checked (by change SignedFits 128 1; unfold SignedFits; decide)
  have hn := checked (w := .w32) (p := p) (x := -x.2)
    (by change SignedFits 32 _; unfold SignedFits; omega)
  have ht := toUnsigned_eq (w := .w7) (p := p) (neg_nonneg.mpr h.le)
    (by change (-x.2).toNat < 128; omega)
  have hp := power_fits (show (-x.2).toNat ≤ 126 by omega)
  simp only [denominatorShift,Term.eval,Ref.read,Unary.eval,ok_bind,Nat.cast_one,ho,
    Cast.failure,hn,ShiftWidth,ht,Binary.eval,Width.bits]
  rw [leftShift_eq (by omega) (by simpa using hp),one_mul]

private theorem negative_eq (p : ℕ) (f : Links) (hx : Valid x) (h : x.2 < 0) (hl : -126 ≤ x.2) :
    negative.eval p f (x,()) = Fraction.result (value x) := by
  rw [negative,Term.eval,Term.eval,Term.eval,ok_bind,Unary.eval,ok_bind,
    denominatorShift_eq p f h hl,ok_bind,Binary.eval,fraction_negative hx h hl]
  rfl

private theorem numeratorShift_eq (p : ℕ) (f : Links) (hx : Valid x) (h : 0 ≤ x.2)
    (hu : x.2 ≤ 127) :
    numeratorShift.eval p f (x,()) = .ok (x.1 * 2^x.2.toNat) := by
  have ht := toUnsigned_eq (w := .w8) (p := p) h
    (by change x.2.toNat < 256; omega)
  rw [numeratorShift,Term.eval,Fraction.promote _ rfl hx.2.1,ok_bind]
  simp only [Term.eval,Ref.read,Unary.eval,ok_bind,Cast.failure,ShiftWidth,ht,Binary.eval,Width.bits]
  exact leftShift_eq (by omega) (product_pow hx.2.1 (by omega)).fits

private theorem integer_run (p fuel : ℕ) (f : Links) (hx : Valid x) (h : 0 ≤ x.2)
    (hu : x.2 ≤ 127) :
    integer.result p fuel (Fraction.foundations p fuel f) (x,()) = Fraction.result (value x) := by
  rw [integer,Code.result_ret,Term.eval,Term.eval,numeratorShift_eq p _ hx h hu,ok_bind,
    Unary.eval]
  exact (integer_eq p fuel f _).trans (congrArg Fraction.result (value_nonneg x.1 h).symm)

private theorem convert_eq (p fuel : ℕ) (f : Links) (hx : Valid x) (hl : -126 ≤ x.2)
    (hu : x.2 ≤ 127) :
    convert.result p fuel (Fraction.foundations p fuel f) (x,()) = Fraction.result (value x) := by
  simp only [convert,Code.result_guard_return,Term.eval,Ref.read,Unary.eval,ok_bind,Nat.cast_zero,
    signed_zero32,Binary.eval,Cmp.eval,decide_eq_true_eq]
  rcases lt_or_ge x.2 0 with h | h
  · rw [if_pos h,negative_eq p _ hx h hl]
  rw [if_neg h.not_gt,integer_run p fuel f hx h hu]

def ToRationalCorrect (proc : Method A Q) : Prop :=
  ∀ p fuel f (x : Pair), Valid x →
    proc.run p fuel (Fraction.foundations p fuel f) (x,()) = Fraction.result (value x)

theorem toRational_correct : ToRationalCorrect toRational := by
  intro p fuel f x hx
  change (Code.guard outside (.err .overflow) convert).result p fuel
    (Fraction.foundations p fuel f) (x,()) = _
  simp only [Code.result_guard_error,outside_eq,ok_bind,decide_eq_true_eq]
  by_cases he : x.2 > 127 ∨ x.2 < -126
  · rw [if_pos he,exponent_too_large hx.1 he]
  rw [if_neg he,convert_eq p fuel f hx (by omega) (by omega)]

end AtgCheck.Zig.Scalar.Dyad
