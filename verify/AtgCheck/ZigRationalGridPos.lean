import AtgCheck.ZigScalarLoop
import AtgCheck.ZigRationalGrid

/-! Source execution for a nonnegative grid exponent. A successful
division removes one radix factor and decreases the required bit
width. On nonzero inputs this bounds the loop independently of the
possibly huge exponent. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {radix a b k i j : ℕ} {e : ℤ}
variable {t : ℤ}

def posState (q : ℚ) (radix : ℕ) (e t : ℤ) (a : ℕ) : Store Positive := (t,a,pair q,radix,e,())

theorem posCond_eq (p : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e t : ℤ) (a : ℕ) :
    posCond.eval p f (posState q radix e t a) = .ok (decide (t < e)) := rfl

theorem posRadix_eq (p : ℕ) (f : Links) (q : ℚ) (e t : ℤ) (a : ℕ) (h : Fits 32 radix) :
    posRadix.eval p f (posState q radix e t a) = .ok radix := by
  rw [posRadix,Term.eval,Term.eval,ok_bind,Unary.eval]
  exact if_pos (show radix < 2^128 from h.trans (by decide))

theorem posInc_eq (p cap : ℕ) (f : Links) (q : ℚ) (radix a : ℕ)
    (he : SignedFits 64 e) (ht : 0 ≤ t) (hlt : t < e) :
    posInc.exec p cap f (posState q radix e t a) =
      Run.pure (posState q radix e (t+1) a) := by
  have one : signed p .w64 1 = .ok 1 :=
    checked (by change SignedFits 64 1; unfold SignedFits; decide)
  have add : signed p .w64 (t+1) = .ok (t+1) :=
    checked (by change SignedFits 64 _; unfold SignedFits at *; omega)
  simp only [posInc,posState,Code.exec,Term.eval,Nat.cast_one,one,Run.expect_ok,Ref.read,
    Integer.eval,add,Ref.set]

theorem posBody_eq (p cap : ℕ) (f : Links) (q : ℚ) (a : ℕ) (e t : ℤ)
    (h : 2 ≤ radix) (hw : Fits 32 radix) :
    posBody.exec p cap f (posState q radix e t a) =
      if radix ∣ a then Run.pure (posState q radix e t (a/radix))
      else (posState q radix e t a,.yield false) := by
  have hr : radix ≠ 0 := by omega
  simp only [posBody,Code.exec,Term.eval,posRadix_eq p f q e t a hw,ok_bind,
    Binary.eval,Bin.eval,if_neg hr,check_zero,Cmp.eval,Run.expect_ok,decide_eq_true_eq,
    ne_eq,← Nat.dvd_iff_mod_eq_zero]
  by_cases hd : radix ∣ a <;> simp [posState,Ref.read,Ref.set,hd]

def posRun (p cap fuel : ℕ) (f : Links) (q : ℚ) (radix : ℕ) (e t : ℤ) (a : ℕ) : Result Bool :=
  Code.iterate posCond posInc posBody (.ret (.bool true)) p cap f fuel (posState q radix e t a)

theorem posRun_eq (p cap fuel : ℕ) (f : Links) (q : ℚ) (h : 2 ≤ radix) (hw : Fits 32 radix)
    (he : SignedFits 64 e) (ht : 0 ≤ t) (hle : t ≤ e) (ha : 0 < a) (hb : Fits fuel a) :
    posRun p cap fuel f q radix e t a = .ok (decide (radix^(e-t).toNat ∣ a)) := by
  induction fuel generalizing t a with
  | zero => unfold Fits at hb; omega
  | succ fuel ih =>
    unfold posRun
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have test := posCond_eq p f q radix e t a
      rw [decide_eq_true hlt] at test
      have body := posBody_eq p cap f q a e t h hw
      have eq : (e-t).toNat = (e-(t+1)).toNat + 1 := by omega
      by_cases hd : radix ∣ a
      · rw [if_pos hd] at body
        rw [Code.loop_next test body (posInc_eq p cap f q radix (a/radix) he ht hlt)]
        have hs := ih (show 0 ≤ t+1 by omega) (by omega) (quotient_pos ha h hd) (shrink_width hb h)
        unfold posRun at hs
        rw [hs]
        simp only [eq,pow_succ',Nat.dvd_div_iff_mul_dvd hd]
      rw [if_neg hd] at body
      rw [Code.loop_return test body]
      have hn : ¬radix^(e-t).toNat ∣ a :=
        fun hp => hd ((dvd_pow_self _ (by omega : (e-t).toNat ≠ 0)).trans hp)
      simp [hn]
    have test := posCond_eq p f q radix t t a
    rw [decide_eq_false (lt_irrefl t)] at test
    rw [Code.loop_false test,Code.result_ret]
    simp [Term.eval]

end Fraction
end AtgCheck.Zig.Scalar
