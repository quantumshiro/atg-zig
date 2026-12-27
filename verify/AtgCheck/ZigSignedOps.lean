import AtgCheck.ZigGenericPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic

/-! All signed-width Ops specializations from width two upwards,
interpreted in any characteristic-zero field. Integer division
remains exact and rejects a nonzero remainder. -/
namespace AtgCheck.Zig.Family.SignedOps
open Ops
variable {R : Type} [Field R] [CharZero R] {w p fuel : ℕ} {x y : ℤ}

def rep (w : ℕ) (x : ℤ) (a : R) : Prop := SignedFits w x ∧ (x:R) = a
def api (p fuel w : ℕ) := Ops.methods p fuel (signedFrame w)

omit [CharZero R] in
lemma outcome (w : ℕ) (x : ℤ) :
    Good Overflow (rep (R := R) w) (narrow w x) (x:R) := by
  unfold narrow
  split
  · rename_i h
    exact And.intro h rfl
  rfl

lemma hzero (hw : 2 ≤ w) : SignedFits w 0 ∧ SignedFits w 1 := by
  have h : 1 < (2:ℤ)^(w-1) := one_lt_pow₀ (by decide) (by omega)
  unfold SignedFits
  omega

omit [CharZero R] in
lemma mul (p fuel w : ℕ) : Multiplies Overflow (rep (R := R) w) (api p fuel w).mul := by
  rintro x y _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
  change Good Overflow _ (Ops.mul.run _ _ _ _) _
  rw [mul_correct,if_pos (by rfl : (signedFrame w).profile.integer = true),checked_signed,
    ← Int.cast_mul]
  exact outcome _ _

theorem laws (hp : 1 < p) (hf : p ≤ fuel) (hw : 2 ≤ w) :
    ExactOps p Overflow (rep (R := R) w) (api p fuel w) := by
  have h1 : rep w (api p fuel w).one (1:R) := ⟨(hzero hw).2,Int.cast_one⟩
  refine ⟨⟨(hzero hw).1,Int.cast_zero⟩,h1,fun x _ _ => check_correct p fuel (signedFrame w) x,
    ?_,?_,?_,?_,?_,mul p fuel w,?_,?_⟩
  · intro n _
    change Good Overflow _ (Ops.fromInt.run _ _ _ _) _
    rw [fromInt_correct,if_pos (by rfl : (signedFrame w).profile.integer = true),checked_signed]
    exact outcome _ _
  · rintro x y _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    refine ⟨decide (x = y),?_,by rw [decide_eq_true_eq,Int.cast_inj]⟩
    change Ops.eql.run p fuel (signedFrame w) (x,y,()) = _
    rw [eql_correct]
    rfl
  · rintro x y _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    change Good Overflow _ (Ops.add.run _ _ _ _) _
    rw [add_correct,if_pos (by rfl : (signedFrame w).profile.integer = true),checked_signed,
      ← Int.cast_add]
    exact outcome _ _
  · rintro x y _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    change Good Overflow _ (Ops.sub.run _ _ _ _) _
    rw [sub_correct,if_pos (by rfl : (signedFrame w).profile.integer = true),checked_signed,
      ← Int.cast_sub]
    exact outcome _ _
  · rintro x _ ⟨_,rfl⟩
    change Good Overflow _ (Ops.neg.run _ _ _ _) _
    rw [neg_correct,if_pos (by rfl : (signedFrame w).profile.integer = true),checked_signed,
      ← Int.cast_neg]
    exact outcome _ _
  · intro x a _
    change Ops.conj.run p fuel (signedFrame w) (x,()) = _
    rw [conj_correct]
    rfl
  intro x a n hn hx
  exact methods_pow_good hp hf hn (mul p fuel w) h1 hx

theorem divides (p fuel w : ℕ) :
    ExactDivision (DivisionError Overflow) (rep (R := R) w) (api p fuel w) := by
  rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
  unfold api
  rw [integer_div _ _ hx hy,signedDivision]
  constructor
  · exact fun h => if_pos (Int.cast_eq_zero.mp h)
  intro h
  have hz := Int.cast_ne_zero.mp h
  rw [if_neg hz]
  by_cases ho : y = -1 ∧ x = -(2^(w-1):ℤ)
  · rw [if_pos ho]
    exact Or.inl rfl
  rw [if_neg ho]
  by_cases hd : y ∣ x
  · rw [if_pos hd]
    apply And.intro (tdiv_fits hx hz ho)
    rw [eq_div_iff h,← Int.cast_mul,Int.tdiv_mul_cancel hd]
  rw [if_neg hd]
  exact Or.inr rfl

theorem exact_ops (hp : 1 < p) (hf : p ≤ fuel) (hw : 2 ≤ w) :
    ExactOps p Overflow (rep (R := R) w) (api p fuel w) ∧
      ExactDivision (DivisionError Overflow) (rep (R := R) w) (api p fuel w) :=
  ⟨laws hp hf hw,divides _ _ _⟩

end AtgCheck.Zig.Family.SignedOps
