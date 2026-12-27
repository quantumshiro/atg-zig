import AtgCheck.ZigRationalGridCancel

/-! All negative exponents, including minInt(i64). At most 128
iterations are needed on the outer loop. A separate fixed budget
of 512 covers every Euclidean gcd invocation. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {radix a b k i j : ℕ} {e : ℤ}
variable {cap : ℕ}

def negDone : Code B Negative := .ret (.binary (.cmpU .eq) s₁ (.nat 1))

def negRun (p cap fuel : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e : ℤ) (k a : ℕ) : Result Bool :=
  Code.iterate negCond negInc negBody negDone p cap (foundations p cap f) fuel
    (negState q radix e k a)

lemma negDone_eq (p cap : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e : ℤ) (k a : ℕ) :
    negDone.result p cap f (negState q radix e k a) = .ok (decide (a=1)) := by
  simp only [negDone,Code.result_ret,negState,Term.eval,Ref.read,ok_bind,check_one128,
    Binary.eval,Cmp.eval]

theorem negRun_eq (p fuel : ℕ) (f : Links) (q : ℚ) (e : ℤ) (k : ℕ)
    (enough : 512 ≤ cap) (hw : Fits 32 radix) (ha : 0 < a) (hf : Fits 128 a)
    (hb : Fits fuel a) :
    negRun p cap fuel f q radix e k a = .ok (decide (a ∣ radix^k)) := by
  induction fuel generalizing a k with
  | zero => unfold Fits at hb; omega
  | succ fuel ih =>
    unfold negRun
    have test := negCond_eq p (foundations p cap f) q radix e k a
    by_cases cond : a ≠ 1 ∧ k > 0
    · rw [decide_eq_true cond] at test
      have body := negBody_eq p f q e k enough hw ha hf
      by_cases hg : Nat.gcd a radix = 1
      · rw [if_pos hg] at body
        rw [Code.loop_return test body]
        simp [coprime_failure cond.1 hg k]
      rw [if_neg hg] at body
      have hp := Nat.gcd_pos_of_pos_left radix ha
      have hg' : 2 ≤ Nat.gcd a radix := by omega
      have ha' := quotient_pos ha hg' (Nat.gcd_dvd_left a radix)
      have hf' : Fits 128 (a / Nat.gcd a radix) := (Nat.div_le_self _ _).trans_lt hf
      have hb' := shrink_width hb hg'
      cases k with
      | zero => omega
      | succ k =>
        rw [Code.loop_next test body (negInc_eq p cap _ q radix e k _)]
        have hs := ih k ha' hf' hb'
        unfold negRun at hs
        rw [hs]
        simp only [cancel_iff ha radix k]
    rw [decide_eq_false cond] at test
    rw [Code.loop_false test,negDone_eq]
    by_cases hone : a = 1
    · simp [hone]
    have hz : k = 0 := by omega
    simp [hz]

theorem negative_eq (p : ℕ) (f : Links) (e : ℤ) (enough : 512 ≤ fuel)
    (hw : Fits 32 radix) (hq : Representable q) :
    negative.result p fuel (foundations p fuel f) (pair q,radix,e,()) =
      .ok (decide (q.den ∣ radix^e.natAbs)) := by
  have hd := denominator_width hq
  have hf : Fits 128 q.den := hd.trans (by decide)
  have hb : Fits fuel q.den := hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have ct : toUnsigned p .w128 q.den = .ok q.den := by
    rw [toUnsigned_eq (m := (q.den:ℤ)) (Int.natCast_nonneg _)
      (by rw [Int.toNat_natCast]; exact hf),Int.toNat_natCast]
  simp only [negative,Code.result_decl,Term.eval,Ref.read,pair,Unary.eval,ok_bind,Cast.failure,ct]
  exact negRun_eq p fuel f q e e.natAbs enough hw q.den_pos hf hb

end Fraction
end AtgCheck.Zig.Scalar
