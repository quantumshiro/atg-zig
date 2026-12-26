import AtgCheck.ZigRationalArithmetic
import Mathlib.Algebra.Order.Field.Rat

/-! Negation, structural equality of canonical records, and exact
order by signed cross-products. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

def NegCorrect (m : Method A Q) : Prop :=
  ∀ p fuel f (a : ℚ), Representable a → m.run p fuel f (pair a,()) = result (-a)

theorem neg_correct : NegCorrect neg := by
  intro p fuel f a ha
  rw [← shrink_eq p]
  have den := checked (w := .w128) (p := p) ha.2 (.err .overflow)
  simp [neg,Method.result,Code.result_ret,pair,Term.eval,Ref.read,ok_bind,
    Unary.eval,Binary.eval,shrink,den]

def EqlCorrect (m : Method AB B) : Prop :=
  ∀ p fuel f (a b : ℚ), m.run p fuel f (pair a,pair b,()) = .ok (decide (a=b))

theorem eql_correct : EqlCorrect eql := by
  intro p fuel f a b
  by_cases e : a = b
  · subst b
    simp [eql,Method.result,Code.result_ret,pair,Term.eval,Ref.read,ok_bind,Unary.eval,
      Binary.eval,Cmp.eval]
  by_cases n : a.num = b.num
  · have d : a.den ≠ b.den := fun h => e (Rat.ext n h)
    simp [eql,Method.result,Code.result_ret,pair,Term.eval,Ref.read,ok_bind,Unary.eval,
      Binary.eval,Cmp.eval,e,n,d]
  simp [eql,Method.result,Code.result_ret,pair,Term.eval,Ref.read,ok_bind,Unary.eval,
    Binary.eval,Cmp.eval,e,n]
  rfl

theorem compare_cross (a b : ℚ) :
    compare (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ)) = compare a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.mpr ((Rat.lt_iff a b).mp h),compare_lt_iff_lt.mpr h]
  · subst b
    simp
  rw [compare_gt_iff_gt.mpr ((Rat.lt_iff b a).mp h),compare_gt_iff_gt.mpr h]

def OrderCorrect (m : Method AB .ordering) : Prop :=
  ∀ p fuel f (a b : ℚ), Representable a → Representable b →
    m.run p fuel f (pair a,pair b,()) = .ok (compare a b)

theorem order_correct : OrderCorrect order := by
  intro p fuel f a b ha hb
  rw [order,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret,Term.eval,crossA_eval _ _ ha hb,ok_bind,crossB_eval _ _ ha hb,
    ok_bind,Binary.eval,compare_cross]

end Fraction
end AtgCheck.Zig.Scalar
