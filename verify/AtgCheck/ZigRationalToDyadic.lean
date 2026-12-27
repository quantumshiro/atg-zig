import AtgCheck.ZigRationalDyadic

/-! Execution of Rational.toDyadic, with the actual Dyadic.init
callee. Every successful conversion back through Dyadic.toRational
returns the original canonical rational pair. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

lemma signed_one (p : ℕ) : signed p .w128 1 = .ok 1 :=
  checked (by change SignedFits 128 1; unfold SignedFits; decide)

private lemma den_eval (p : ℕ) (f : Links) (q : ℚ) :
    (Term.unary .den s₀ : Term A (I .w128)).eval p f (pair q,()) = .ok (q.den:ℤ) := rfl

private def predecessor : Term A (I .w128) :=
  .binary (.int .sub) (.unary .den s₀) (.lit 1)

private theorem predecessor_eval (p : ℕ) (f : Links) (h : Representable q) :
    predecessor.eval p f (pair q,()) = .ok ((q.den-1 : ℕ):ℤ) := by
  have hd := denominator_width h
  have hp := q.den_pos
  have d := checked (w := .w128) (p := p) (x := (q.den:ℤ)-1)
    (by change SignedFits 128 _; unfold SignedFits; omega)
  have he : (q.den:ℤ)-1 = ((q.den-1 : ℕ):ℤ) := by omega
  rw [predecessor,Term.eval,den_eval,ok_bind,Term.eval,
    Nat.cast_one,signed_one,ok_bind,Binary.eval,Integer.eval]
  exact d.trans (congrArg Except.ok he)

theorem powerTest_eval (p : ℕ) (f : Links) (h : Representable q) :
    powerTest.eval p f (pair q,()) = .ok ((q.den &&& (q.den-1) : ℕ):ℤ) := by
  have hd := denominator_width h
  change (Term.binary (.int .bitAnd) (.unary .den s₀) (.parens predecessor)).eval p f (pair q,()) = _
  rw [Term.eval,Term.eval,Term.eval,ok_bind,Unary.eval,ok_bind,Term.eval,predecessor_eval _ _ h,
    ok_bind,Binary.eval,Integer.eval]
  exact congrArg Except.ok (bitAnd_left hd (show q.den-1 < 2^127 by omega))

lemma power_guard (p : ℕ) (f : Links) (h : Representable q) :
    (Term.binary (.cmpI .ne) powerTest (.lit 0)).eval p f (pair q,()) =
      .ok (decide ((q.den &&& (q.den-1)) ≠ 0)) := by
  rw [Term.eval,powerTest_eval _ _ h,ok_bind,Term.eval,Nat.cast_zero,Dyad.signed_zero128,
    ok_bind,Binary.eval,Cmp.eval]
  simp

lemma safe_inverse {j : ℕ} (hj : j ≤ 126) : SignedFits 32 (-(j:ℤ)) := by
  unfold SignedFits
  omega

private def trailingTerm : Term A (.count .w128) :=
  .unary .ctz (.unary .den s₀)

private theorem trailing_eval (p : ℕ) (f : Links) (h : Representable q) {j : ℕ}
    (hq : q.den = 2^j) : trailingTerm.eval p f (pair q,()) = .ok j := by
  have hj := power_le h hq
  have hct : trailing 128 (q.den:ℤ).natAbs = j := by
    rw [hq,Nat.cast_pow,Nat.cast_ofNat,Dyad.power_shift 128 j (by omega)]
  exact congrArg Except.ok hct

theorem inversePower_eval (p : ℕ) (f : Links) (h : Representable q) {j : ℕ}
    (hq : q.den = 2^j) : inversePower.eval p f (pair q,()) = .ok (-(j:ℤ)) := by
  have hj := power_le h hq
  have a := checked (p := p) (w := .w32) (x := (j:ℤ))
    (by change SignedFits 32 _; unfold SignedFits; omega)
  have b := checked (p := p) (w := .w32) (safe_inverse hj)
  change (Term.unary .neg (.unary (.countI .asTy) trailingTerm) : Term A (I .w32)).eval p f (pair q,()) = _
  rw [Term.eval,Term.eval,trailing_eval _ _ h hq,ok_bind,Unary.eval,Cast.failure,a,ok_bind,
    Unary.eval,b]
  decide

def initLinks (p fuel : ℕ) (f : Links) : Links :=
  { f with init := fun n e => Dyad.init.run p fuel (Dyad.base p fuel f) (n,e,()) }

theorem toDyadic_run (p fuel : ℕ) (f : Links) (h : Representable q) :
    toDyadic.run p fuel (initLinks p fuel f) (pair q,()) = dyadicResult q := by
  classical
  rw [toDyadic,Method.result]
  change (Code.guard _ (.err .notDyadic) _).result _ _ _ _ = _
  simp only [Code.result_guard_error,power_guard _ _ h,ok_bind,decide_eq_true_eq,ne_eq,
    bit_criterion,dyadicResult]
  by_cases he : Dyad.Exact q
  · obtain ⟨j,hq⟩ := (exact_iff_power q).mp he
    rw [if_neg (not_not.mpr he),if_pos he,Code.result_ret,Term.eval,Term.eval,Term.eval,
      ok_bind,Unary.eval,ok_bind,inversePower_eval _ _ h hq,ok_bind,Binary.eval]
    exact (Dyad.init_run p fuel f h.1 (safe_inverse (power_le h hq))).trans
      (congrArg Dyad.result (power_value hq))
  rw [if_pos he,if_neg he]

def ToDyadicCorrect (proc : Method A D) : Prop :=
  ∀ p fuel f (q : ℚ), Representable q →
    proc.run p fuel (initLinks p fuel f) (pair q,()) = dyadicResult q

theorem toDyadic_correct : ToDyadicCorrect toDyadic := by
  intro p fuel f q h
  exact toDyadic_run _ _ _ h

theorem round_trip (p fuel : ℕ) (f : Links) (h : Representable q) (he : Dyad.Exact q) :
    ∃ z : Pair, toDyadic.run p fuel (initLinks p fuel f) (pair q,()) = .ok z ∧
      Dyad.toRational.run p fuel (foundations p fuel f) (z,()) = .ok (pair q) := by
  obtain ⟨z,hz⟩ := exact_fits h he
  exact ⟨z,(toDyadic_run _ _ _ h).trans (dyadic_success.mpr hz),
    (Dyad.toRational_correct _ _ _ z hz.1).trans ((success _ _).mpr (by rw [hz.2]; exact ⟨h,rfl⟩))⟩

end Fraction
end AtgCheck.Zig.Scalar
