import AtgCheck.ZigDyadDivision

/-! The gap guard is exact. For a gap of at least 128, aligning the
two nonzero coefficients gives an odd integer of magnitude strictly
greater than 2^127, regardless of cancellation. The proof uses
unbounded powers and does not require a machine shift. -/
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

def combineValue (minus : Bool) (a b : ℚ) : ℚ := if minus then a-b else a+b
def coeff (minus : Bool) (a b : ℤ) : ℤ := if minus then a-b else a+b
def gap (x y : Pair) := max x.2 y.2 - min x.2 y.2
def scaled (x : Pair) (k : ℤ) := x.1 * 2^(x.2-k).toNat

lemma value_scaled (h : k ≤ x.2) : value (scaled x k,k) = value x := value_scale _ h

lemma combine_scaled (minus : Bool) (hx : k ≤ x.2) (hy : k ≤ y.2) :
    value (coeff minus (scaled x k) (scaled y k),k) =
      combineValue minus (value x) (value y) := by
  rw [← value_scaled hx,← value_scaled hy]
  cases minus <;> simp [combineValue,coeff,value,add_mul,sub_mul]

lemma scaled_even (h : k < x.2) : Even (scaled x k) := by
  rw [scaled,even_iff_two_dvd]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

lemma scaled_large (hz : x.1 ≠ 0) (h : 128 ≤ x.2-k) :
    2^128 ≤ (scaled x k).natAbs := by
  rw [scaled,Int.natAbs_mul,Int.natAbs_pow]
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 128 ≤ (x.2-k).toNat by omega)).trans
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hz))

lemma gap_overflow_add (hx : Valid x) (ha : x.1 ≠ 0) (hb : y.1 ≠ 0) (h : 128 ≤ y.2-x.2) :
    result (value x + value y) = .error (.err .overflow) := by
  have eq : value (x.1 + scaled y x.2,x.2) = value x + value y := by
    rw [← value_scaled (show x.2 ≤ y.2 by omega)]
    simp [value,add_mul]
  rw [← eq]
  refine too_large (of_odd ((hx.1.odd ha).add_even (scaled_even (by omega))) _) ?_
  intro fit
  have ha' := hx.safe
  have hb' := scaled_large hb h
  have hf := magnitude fit.1
  change (x.1 + scaled y x.2).natAbs ≤ 2^127 at hf
  unfold Safe at ha'
  omega

def orient (minus : Bool) (x : Pair) : Pair := if minus then (-x.1,x.2) else x

lemma orient_valid (minus : Bool) (h : Valid x) : Valid (orient minus x) := by
  cases minus
  · exact h
  exact negate_valid h

lemma orient_ne (minus : Bool) (h : x.1 ≠ 0) : (orient minus x).1 ≠ 0 := by
  cases minus <;> simp [orient,h]

lemma orient_exp (minus : Bool) (x : Pair) : (orient minus x).2 = x.2 := by
  cases minus <;> rfl

lemma combine_orient (minus : Bool) (x y : Pair) :
    combineValue minus (value x) (value y) = value x + value (orient minus y) := by
  cases minus <;> simp [combineValue,orient,value,sub_eq_add_neg]

theorem gap_overflow (minus : Bool) (hx : Valid x) (hy : Valid y)
    (ha : x.1 ≠ 0) (hb : y.1 ≠ 0) (h : 128 ≤ gap x y) :
    result (combineValue minus (value x) (value y)) = .error (.err .overflow) := by
  rw [combine_orient]
  unfold gap at h
  rcases le_total x.2 y.2 with he | he
  · exact gap_overflow_add hx ha (orient_ne minus hb) (by rw [orient_exp]; omega)
  rw [add_comm]
  exact gap_overflow_add (orient_valid minus hy) (orient_ne minus hb) ha
    (by rw [orient_exp]; omega)

lemma scaled_small (hx : Valid x) (h : x.2-k < 128) : (scaled x k).natAbs < 2^254 := by
  rw [scaled,Int.natAbs_mul,Int.natAbs_pow]
  have hs : x.1.natAbs < 2^127 := hx.safe
  have hpow : (2:ℕ)^(x.2-k).toNat ≤ 2^127 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left _ hpow).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hs (by decide : 0 < 2^127)).trans_eq (by decide))

lemma coeff_safe (minus : Bool) (ha : m.natAbs < 2^254) (hb : n.natAbs < 2^254) :
    Safe 256 (coeff minus m n) := by
  cases minus
  · exact add_safe ha hb
  exact sub_safe ha hb

end AtgCheck.Zig.Scalar.Dyad
