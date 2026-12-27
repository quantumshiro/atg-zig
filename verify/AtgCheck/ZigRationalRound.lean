import AtgCheck.ZigRationalRoundSetup

/-! Exact source-level rounding on all reduced fractions and
all u7 precision arguments, including negative half ties. The final
normalizer can return Overflow for an unrepresentable grid point. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {bits : ℕ}

lemma signed_zero256 (p : ℕ) : signed p .w256 0 = .ok 0 :=
  checked (by change SignedFits 256 0; unfold SignedFits; decide)

lemma signed_one256 (p : ℕ) : signed p .w256 1 = .ok 1 :=
  checked (by change SignedFits 256 1; unfold SignedFits; decide)

theorem cmpRem_eval (p : ℕ) (f : Links) (bits : ℕ) (n x y : ℤ) (op : Cmp)
    (h : Representable q) :
    (cmpRem op).eval p f (y,x,n,pair q,bits,()) = .ok (op.eval y (q.den:ℤ)) := by
  rw [cmpRem,Term.eval,Term.eval,ok_bind,promote .implicit rfl h.2,ok_bind,Binary.eval]
  rfl

theorem oddTest_eval (p : ℕ) (f : Links) (q : ℚ) (bits : ℕ) (n x y : ℤ) :
    oddTest.eval p f (y,x,n,pair q,bits,()) = .ok (decide (x % 2 ≠ 0)) := by
  simp only [oddTest,Term.eval,Ref.read,ok_bind,Nat.cast_zero,Nat.cast_one,signed_zero256,
    signed_one256,Binary.eval,Integer.eval,Cmp.eval,Width.bits,bitAnd_one]

theorem increment_eval (p : ℕ) (f : Links) (bits : ℕ) (n x y : ℤ) (h : Representable q) :
    increment.eval p f (y,x,n,pair q,bits,()) = .ok (decide (up y q.den x)) := by
  rw [increment,or_ok (cmpRem_eval _ _ _ _ _ _ .gt h)
    (show (Term.parens _).eval _ _ _ = .ok _ from ?_)]
  · simp [up,Cmp.eval]
    rfl
  rw [Term.eval]
  simpa [Cmp.eval] using and_ok (cmpRem_eval p f bits n x y .eq h) (oddTest_eval p f q bits n x y)

theorem rounded_eval (p : ℕ) (f : Links) (bits : ℕ) (n x y : ℤ) (h : Representable q)
    (hr : SignedFits 256 (bump y q.den x)) :
    rounded.eval p f (y,x,n,pair q,bits,()) = .ok (bump y q.den x) := by
  rw [rounded,Term.eval,Term.eval,ok_bind,Term.eval,increment_eval _ _ _ _ _ _ h,ok_bind,
    Unary.eval]
  have ht := checked (w := .w256) (p := p) hr
  by_cases hi : up y q.den x <;>
    simp [Ref.read,hi,signed_zero256,signed_one256,ok_bind,Binary.eval,Integer.eval]
  · simpa [bump,hi] using ht
  simpa [bump,hi] using ht

theorem roundBack_eq (p fuel : ℕ) (f : Links) (q : ℚ) (n x y : ℤ)
    (hb : Fits 7 bits) (hr : SignedFits 256 d) :
    roundBack.result p fuel (Dyad.base p fuel f) (d,y,x,n,pair q,bits,()) =
      Dyad.result (gridPoint bits d) := by
  rw [roundBack,Code.result_ret]
  refine Dyad.call_normalize rfl ?_ hr (bits_safe hb)
  have b := bits_le hb
  have a := checked (w := .w64) (p := p) (x := (bits:ℤ))
    (by change SignedFits 64 _; unfold SignedFits; omega)
  have he := checked (w := .w64) (p := p) (Dyad.extend33 (bits_safe hb))
  rw [Term.eval,Term.eval,Term.eval,ok_bind,Unary.eval]
  simp only [Ref.read,Cast.failure]
  rw [a,ok_bind,Unary.eval,he]

theorem roundBinary_run (p fuel : ℕ) (f : Links) (h : Representable q) (hb : Fits 7 bits) :
    roundBinary.run p fuel (Dyad.base p fuel f) (pair q,bits,()) =
      Dyad.result (gridPoint bits (roundedInt q bits)) := by
  rw [roundBinary,Method.result]
  change (Code.decl _ _ _ enlarged _).result _ _ _ _ = _
  rw [Code.result_decl,enlarged_eval _ _ h hb,ok_bind,Code.result_decl,
    floor_eval _ _ _ h (scaled_bound h hb),ok_bind,Code.result_decl,
    doubled_eval _ _ _ _ _ h,ok_bind,Code.result_decl,rounded_eval _ _ _ _ _ _ h (rounded_safe h hb),
    ok_bind]
  exact roundBack_eq p fuel f _ _ _ _ hb (rounded_safe h hb)

def RoundBinaryCorrect (proc : Method Bits D) : Prop :=
  ∀ p fuel f (q : ℚ) (bits : ℕ), Representable q → Fits 7 bits →
    ∃ z, IsRounded q bits z ∧ NearestEven (q*2^bits) z ∧
      proc.run p fuel (Dyad.base p fuel f) (pair q,bits,()) = Dyad.result (gridPoint bits z)

theorem roundBinary_correct : RoundBinaryCorrect roundBinary := by
  intro p fuel f q bits h hb
  exact ⟨_,rounded_spec q bits,rounded_even q bits,roundBinary_run p fuel f h hb⟩

end Fraction
end AtgCheck.Zig.Scalar
