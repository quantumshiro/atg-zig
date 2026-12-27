import AtgCheck.ZigDyadCombine

/-! Grid membership and exact denominators. A negative exponent
means a fractional power even for a composite radix. For dyadics the
denominator is exactly 2^max(0,-exp), with zero in normal form. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar

def Multiple (q : ℚ) (radix : ℕ) (e : ℤ) : Prop :=
  2 ≤ radix ∧ ∃ n : ℤ, q = (n:ℚ) * (radix:ℚ)^e

namespace Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

theorem multiple_iff (hx : Normal x) (e : ℤ) :
    Multiple (value x) 2 e ↔ x.1 = 0 ∨ e ≤ x.2 := by
  simp only [Multiple,le_refl,true_and,Nat.cast_ofNat]
  constructor
  · rintro ⟨n,h⟩
    exact or_iff_not_imp_left.mpr fun hn =>
      odd_exp_le (n := n) (hx.odd hn) h
  rintro (hz | h)
  · exact ⟨0,by rw [value_eq_zero.mpr hz]; simp⟩
  exact ⟨scaled x e,(value_scaled h).symm⟩

def MultipleCorrect (proc : Method AE B) : Prop :=
  ∀ p fuel f (x : Pair) (e : ℤ), Valid x → SignedFits 64 e →
    ∃ b : Bool, proc.run p fuel f (x,e,()) = .ok b ∧ (b = true ↔ Multiple (value x) 2 e)

theorem multiple_correct : MultipleCorrect multiple := by
  intro p fuel f x e hx _
  refine ⟨decide (x.1 = 0 ∨ e ≤ x.2),?_,by rw [decide_eq_true_eq,multiple_iff hx.1]⟩
  have s := checked (w := .w64) (p := p) (widen32 hx.2.2)
  by_cases hz : x.1 = 0 <;>
    simp [multiple,Method.result,Code.result_ret,Term.eval,Ref.read,Unary.eval,ok_bind,
      signed_zero128,Binary.eval,Cmp.eval,Cast.failure,hz,s]
  rfl

lemma value_nonneg (m : ℤ) (h : 0 ≤ e) : value (m,e) = ((m * 2^e.toNat : ℤ):ℚ) := by
  rw [value]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg h]

lemma value_nonpos (m : ℤ) (h : e ≤ 0) :
    value (m,e) = Rat.divInt m (2^(-e).toNat) := by
  rw [value,Rat.divInt_eq_div]
  simp only [Int.cast_pow,Int.cast_ofNat,← zpow_natCast,
    Int.toNat_of_nonneg (neg_nonneg.mpr h),zpow_neg,div_inv_eq_mul]

lemma odd_gcd (h : Odd m) (a : ℕ) : Int.gcd (2^a) m = 1 := by
  have g : Nat.Coprime 2 m.natAbs := by
    change Nat.gcd 2 m.natAbs = 1
    rw [Nat.gcd_rec,Nat.odd_iff.mp (Int.natAbs_odd.mpr h)]
    decide
  rw [Int.gcd_def,Int.natAbs_pow]
  exact g.pow_left a

lemma odd_fraction (h : Odd m) (a : ℕ) :
    Fraction.pair (Rat.divInt m (2^a)) = (m,2^a) := by
  have hp : 0 < (2:ℤ)^a := by positivity
  rw [Fraction.pair,Rat.num_divInt,Rat.den_divInt,Int.sign_eq_one_of_pos hp,
    if_neg hp.ne',odd_gcd h]
  simp

lemma neg_odd (hx : Normal x) (h : x.2 < 0) : Odd x.1 :=
  hx.odd fun hz => h.ne (hx.zero hz)

theorem denominator (hx : Normal x) : (value x).den = 2^(-x.2).toNat := by
  change (value (x.1,x.2)).den = _
  rcases lt_or_ge x.2 0 with h | h
  · rw [value_nonpos _ h.le,Rat.den_divInt,if_neg (by positivity),odd_gcd (neg_odd hx h)]
    simp [Int.natAbs_pow]
  rw [value_nonneg _ h,Rat.den_intCast,Int.toNat_of_nonpos (neg_nonpos.mpr h),pow_zero]

lemma signed_zero32 (p : ℕ) : signed p .w32 0 = .ok 0 :=
  checked (by change SignedFits 32 0; unfold SignedFits; decide)

theorem denominatorBits_run (p fuel : ℕ) (f : Links) (x : Pair) :
    denominatorBits.run p fuel f (x,()) = .ok (-x.2).toNat := by
  simp only [denominatorBits,Method.result,Code.result_ret,Term.eval,Ref.read,Unary.eval,
    ok_bind,Nat.cast_zero,signed_zero32,Binary.eval,Cmp.eval,decide_eq_true_eq,check_zero]
  change (if x.2 < 0 then Except.ok x.2.natAbs else Except.ok 0 : Result ℕ) = _
  split
  · rename_i h
    rw [show x.2.natAbs = (-x.2).toNat by omega]
  rw [show (-x.2).toNat = 0 by omega]

def DenominatorBitsCorrect (proc : Method A (U .w32)) : Prop :=
  ∀ p fuel f (x : Pair), Valid x →
    ∃ bits, proc.run p fuel f (x,()) = .ok bits ∧ Fits 32 bits ∧ (value x).den = 2^bits

lemma bits_bound (hx : Valid x) : Fits 32 (-x.2).toNat := by
  have h := hx.2.2
  unfold SignedFits at h
  unfold Fits
  omega

theorem denominatorBits_correct : DenominatorBitsCorrect denominatorBits := by
  intro p fuel f x hx
  exact ⟨_,denominatorBits_run p fuel f x,bits_bound hx,denominator hx.1⟩

end Dyad
end AtgCheck.Zig.Scalar
