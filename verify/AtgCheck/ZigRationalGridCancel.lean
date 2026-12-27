import AtgCheck.ZigRationalGridPos

/-! A negative-exponent iteration calls the linked u256 gcd, checks
the result fits u128, and either returns false or updates the local
denominator exactly before decrementing the remaining exponent. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {radix a b k i j : ℕ} {e : ℤ}

def negState (q : ℚ) (radix : ℕ) (e : ℤ) (k a : ℕ) : Store Negative := (k,a,pair q,radix,e,())

lemma check_one128 (p : ℕ) : check p .w128 1 = .ok 1 :=
  if_pos (by change 1 < (2:ℕ)^128; decide)

lemma check_one64 (p : ℕ) : check p .w64 1 = .ok 1 :=
  if_pos (by change 1 < (2:ℕ)^64; decide)

theorem negCond_eq (p : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e : ℤ) (k a : ℕ) :
    negCond.eval p f (negState q radix e k a) = .ok (decide (a ≠ 1 ∧ k > 0)) := by
  by_cases ha : a = 1 <;> simp [negCond,negState,Term.eval,Ref.read,ok_bind,check_one128,
    check_zero,Binary.eval,Cmp.eval,ha]
  rfl

theorem negInc_eq (p cap : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e : ℤ) (k a : ℕ) :
    negInc.exec p cap f (negState q radix e (k+1) a) = Run.pure (negState q radix e k a) := by
  simp [negInc,negState,Code.exec,Term.eval,check_one64,Ref.read,Bin.eval,Ref.set]

theorem common_eval (p : ℕ) (f : Links) (q : ℚ) (e : ℤ) (k : ℕ) (enough : 512 ≤ fuel)
    (hw : Fits 32 radix) (ha : 0 < a) (hf : Fits 128 a) :
    common.eval p (foundations p fuel f) (negState q radix e k a) = .ok (Nat.gcd a radix) := by
  have hw' : Fits 256 radix := hw.trans (by decide)
  have hf' : Fits 256 a := hf.trans (by decide)
  have cr : check p .w256 radix = .ok radix := if_pos hw'
  have ca : check p .w256 a = .ok a := if_pos hf'
  have hg : Fits 128 (Nat.gcd a radix) := (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)).trans_lt hf
  have cg : check p .w128 (Nat.gcd a radix) = .ok (Nat.gcd a radix) := if_pos hg
  simp only [common,negState,Term.eval,Unary.eval,Binary.eval,Ref.read,ok_bind,Cast.failure,
    ca,cr,gcd_call p f enough _ _ hf' hw',cg]

private theorem cancel_exec (p cap : ℕ) (f : Links) (q : ℚ) (e : ℤ) (k a radix g : ℕ)
    (hg : g ≠ 0) :
    cancel.exec p cap f (g,negState q radix e k a) =
      if g = 1 then ((g,negState q radix e k a),.yield false)
      else Run.pure (g,negState q radix e k (a/g)) := by
  by_cases h : g = 1
  · subst g
    simp [cancel,Code.exec,Term.eval,Ref.read,ok_bind,Binary.eval,Cmp.eval,check_one128]
  simp [cancel,Code.exec,Term.eval,Ref.read,ok_bind,Binary.eval,Cmp.eval,check_one128,
    h,hg,Bin.eval,negState,Ref.set]

theorem negBody_eq (p : ℕ) (f : Links) (q : ℚ) (e : ℤ) (k : ℕ) (enough : 512 ≤ fuel)
    (hw : Fits 32 radix) (ha : 0 < a) (hf : Fits 128 a) :
    negBody.exec p fuel (foundations p fuel f) (negState q radix e k a) =
      if Nat.gcd a radix = 1 then (negState q radix e k a,.yield false)
      else Run.pure (negState q radix e k (a / Nat.gcd a radix)) := by
  have hg := (Nat.gcd_pos_of_pos_left radix ha).ne'
  rw [negBody,Code.exec,common_eval p f q e k enough hw ha hf,Run.expect_ok,Run.enter,
    cancel_exec p fuel _ q e k a radix _ hg]
  split <;> rfl

end Fraction
end AtgCheck.Zig.Scalar
