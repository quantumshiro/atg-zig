import AtgCheck.ZigRationalNearestSpec
import AtgCheck.ZigScalarRules

/-! Source evaluation of the widened numerator, floor quotient,
and doubled remainder. The bounds include minInt(i128) shifted
left by 127, a valid i256 operation. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {bits : ℕ}

lemma bits_le (h : Fits 7 bits) : bits ≤ 127 := by unfold Fits at h; omega

lemma bits_safe (h : Fits 7 bits) : SignedFits 33 (-(bits:ℤ)) := by
  unfold Fits at h
  unfold SignedFits
  omega

lemma scaled_bound (h : Representable q) (hb : Fits 7 bits) :
    (scaled q bits).natAbs ≤ 2^254 := by
  rw [scaled,Int.natAbs_mul,Int.natAbs_pow]
  exact (Nat.mul_le_mul (magnitude h.1)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (bits_le hb))).trans_eq (by decide)

lemma floor_bound (hd : 0 < d) (hn : n.natAbs ≤ 2^254) :
    -(2^254:ℤ) ≤ n / d ∧ n / d ≤ 2^254 := by
  have h1 : (1:ℤ) ≤ d := hd
  have hl := Int.mul_le_mul_of_nonpos_left (by decide : -(2:ℤ)^254 ≤ 0) h1
  have hu := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:ℤ) ≤ 2^254)
  rw [mul_one] at hl hu
  constructor
  · exact (Int.le_ediv_iff_mul_le hd).mpr (by omega)
  exact (Int.ediv_le_iff_le_mul hd).mpr (by omega)

lemma rounded_safe (h : Representable q) (hb : Fits 7 bits) :
    SignedFits 256 (roundedInt q bits) := by
  have hs := floor_bound (den_pos q) (scaled_bound h hb)
  unfold SignedFits roundedInt nearest bump
  split <;> omega

lemma double_safe (n : ℤ) (hd : 0 < d) (hw : SignedFits 128 d) :
    SignedFits 256 (2 * (n % d)) := by
  have hl := Int.emod_nonneg n hd.ne'
  have hu := Int.emod_lt_of_pos n hd
  unfold SignedFits at *
  omega

theorem enlarged_eval (p : ℕ) (f : Links) (h : Representable q) (hb : Fits 7 bits) :
    enlarged.eval p f (pair q,bits,()) = .ok (scaled q bits) := by
  have hu : (Term.unary (.castU (v := .w8) .implicit) s₁ : Term Bits (U .w8)).eval p f
      (pair q,bits,()) = .ok bits := by
    rw [Term.eval,Term.eval,ok_bind,Unary.eval]
    exact if_pos (show bits < 256 by have := bits_le hb; omega)
  have hm := Dyad.product_pow h.1 (bits_le hb)
  rw [enlarged,Term.eval,promote .asTy rfl h.1,ok_bind]
  have hl : leftShift 256 q.num bits = .ok (scaled q bits) :=
    leftShift_eq (by have := bits_le hb; omega) hm.fits
  change ((Term.unary (.castU (v := .w8) .implicit) s₁ : Term Bits (U .w8)).eval p f
    (pair q,bits,()) >>= fun k => leftShift 256 q.num k) = _
  rw [hu,ok_bind,hl]

theorem floor_eval (p : ℕ) (f : Links) (bits : ℕ) (h : Representable q) (hn : n.natAbs ≤ 2^254) :
    floor.eval p f (n,pair q,bits,()) = .ok (n / (q.den:ℤ)) := by
  have hd := den_pos q
  have hf := floor_bound hd hn
  have hw : SignedFits 256 (n / (q.den:ℤ)) := by unfold SignedFits; omega
  rw [floor,Term.eval,Term.eval,ok_bind,promote .implicit rfl h.2,ok_bind,Binary.eval,Integer.eval]
  change (if (q.den:ℤ) = 0 then Except.error (.trap .divisionByZero)
    else signed p .w256 (n.fdiv q.den)) = _
  rw [if_neg hd.ne',Int.fdiv_eq_ediv,if_pos (Or.inl hd.le),sub_zero,
    checked (w := .w256) (p := p) hw]

theorem doubled_eval (p : ℕ) (f : Links) (bits : ℕ) (n x : ℤ) (h : Representable q) :
    doubled.eval p f (x,n,pair q,bits,()) = .ok (2*(n % (q.den:ℤ))) := by
  have hd := den_pos q
  have hw := double_safe n hd h.2
  have two : signed p .w256 2 = .ok 2 :=
    checked (by change SignedFits 256 2; unfold SignedFits; decide)
  rw [doubled,Term.eval,Term.eval,Nat.cast_ofNat,two,ok_bind,Term.eval,Term.eval,ok_bind,
    promote .implicit rfl h.2,ok_bind,Binary.eval,Integer.eval,if_neg hd.not_ge,ok_bind,
    Binary.eval,Integer.eval]
  exact checked (w := .w256) (p := p) hw

end Fraction
end AtgCheck.Zig.Scalar
