import AtgCheck.ZigRationalGridNeg

/-! Complete source theorem for Rational.multiple. The proposition
covers every u32 radix, rejects 0 and 1 even on zero input, and
treats negative exponents as fractional grid spacings. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {radix a b k i j : ℕ} {e : ℤ}

lemma signed_zero64 (p : ℕ) : signed p .w64 0 = .ok 0 :=
  checked (by change SignedFits 64 0; unfold SignedFits; decide)

theorem nonnegative_eq (p : ℕ) (f : Links) (enough : 128 ≤ fuel) (h : 2 ≤ radix)
    (hw : Fits 32 radix) (hq : Representable q) (hn : q.num ≠ 0)
    (he : SignedFits 64 e) (he' : 0 ≤ e) :
    nonnegative.result p fuel f (pair q,radix,e,()) =
      .ok (decide (q.den = 1 ∧ radix^e.toNat ∣ q.num.natAbs)) := by
  have hf : Fits 128 q.num.natAbs := (magnitude hq.1).trans_lt (by decide)
  have hb : Fits fuel q.num.natAbs := hf.trans_le (Nat.pow_le_pow_right (by decide) enough)
  have hs := posRun_eq p fuel fuel f q h hw he (le_refl 0) he' (Int.natAbs_pos.mpr hn) hb
  have test : (Term.binary (.cmpI .ne) (.unary .den s₀) (.lit 1) : Term Grid B).eval p f
      (pair q,radix,e,()) = .ok (decide (q.den ≠ 1)) := by
    simp [Term.eval,Unary.eval,Ref.read,pair,ok_bind,Nat.cast_one,signed_one,Binary.eval,Cmp.eval]
  rw [nonnegative,Code.result_guard_return,test,ok_bind]
  by_cases hd : q.den = 1
  · simp only [hd,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
      true_and,Code.result_decl,Term.eval,Unary.eval,Ref.read,pair,ok_bind,
      Nat.cast_zero,signed_zero64]
    simp only [sub_zero,posRun,posState,pair,hd] at hs
    exact hs
  simp [hd,Term.eval]

private def chooseGrid : Code B Grid :=
  .guard (.binary (.cmpI .ge) s₂ (.lit 0)) nonnegative negative

private theorem chooseGrid_eq (p : ℕ) (f : Links) (enough : 512 ≤ fuel) (h : 2 ≤ radix)
    (hw : Fits 32 radix) (hq : Representable q) (hn : q.num ≠ 0) (he : SignedFits 64 e) :
    ∃ b : Bool, chooseGrid.result p fuel (foundations p fuel f) (pair q,radix,e,()) = .ok b ∧
      (b = true ↔ Multiple q radix e) := by
  have test : (Term.binary (.cmpI .ge) s₂ (.lit 0) : Term Grid B).eval p
      (foundations p fuel f) (pair q,radix,e,()) = .ok (decide (0 ≤ e)) := by
    simp only [Term.eval,Ref.read,ok_bind,Nat.cast_zero,signed_zero64,Binary.eval,Cmp.eval]
  unfold chooseGrid
  rcases le_or_gt 0 e with he' | he'
  · rw [decide_eq_true he'] at test
    refine ⟨_,Code.guard_true test
      (nonnegative_eq p _ (by omega : 128 ≤ fuel) h hw hq hn he he') negative,?_⟩
    rw [decide_eq_true_eq,positive_multiple q h he']
  rw [decide_eq_false he'.not_ge] at test
  rw [Code.guard_false test]
  refine ⟨_,negative_eq p f e enough hw hq,?_⟩
  rw [decide_eq_true_eq,negative_multiple q h he']

def MultipleCorrect (proc : Method Grid B) : Prop :=
  ∀ p fuel f (q : ℚ) (radix : ℕ) (e : ℤ), 512 ≤ fuel → Representable q →
    Fits 32 radix → SignedFits 64 e →
    ∃ b : Bool, proc.run p fuel (foundations p fuel f) (pair q,radix,e,()) = .ok b ∧
      (b = true ↔ Multiple q radix e)

theorem multiple_correct : MultipleCorrect multiple := by
  intro p fuel f q radix e enough hq hw he
  have two : check p .w32 2 = .ok 2 := if_pos (by change 2 < 2^32; decide)
  change ∃ b : Bool, (Code.guard (.binary (.cmpU .lt) s₁ (.nat 2)) (.ret (.bool false))
    (.guard (.binary (.cmpI .eq) (.unary .num s₀) (.lit 0)) (.ret (.bool true))
      chooseGrid)).result p fuel (foundations p fuel f) (pair q,radix,e,()) = .ok b ∧ _
  simp only [Code.result_guard_return,Term.eval,Ref.read,ok_bind,two,Unary.eval,pair,
    Nat.cast_zero,Dyad.signed_zero128,Binary.eval,Cmp.eval,decide_eq_true_eq]
  by_cases h : radix < 2
  · rw [if_pos h]
    exact ⟨false,rfl,iff_of_false (by decide) (fun a => h.not_ge a.1)⟩
  rw [if_neg h]
  by_cases hn : q.num = 0
  · rw [if_pos hn]
    exact ⟨true,rfl,iff_of_true rfl (by rw [Rat.num_eq_zero.mp hn]; exact multiple_zero (le_of_not_gt h) e)⟩
  rw [if_neg hn]
  exact chooseGrid_eq p f enough (le_of_not_gt h) hw hq hn he

end Fraction
end AtgCheck.Zig.Scalar
