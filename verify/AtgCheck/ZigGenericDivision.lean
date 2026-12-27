import AtgCheck.ZigGenericSigned

/-! Division through the Ops dispatcher, including the initial call
to its own equality method. Both scalar records and signed integer
specializations are covered. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}
variable {w : ℕ} {x y : ℤ}

private def nonzero : Code .data AB := .guard (.flag .integer) signedDiv largerDiv

private theorem on_integer (p fuel : ℕ) (hx : SignedFits w x) (hy : SignedFits w y) (hz : y ≠ 0) :
    nonzero.result p fuel (link p fuel (signedFrame w)) (x,y,()) = signedDivision w x y := by
  let g := link p fuel (signedFrame w)
  have out := signedDiv_eq p fuel hx hy hz
  have h : (signedDiv.exec p fuel g (x,y,())).2 ≠ .next := by
    intro hn
    change Scalar.returned (signedDiv.exec p fuel g (x,y,())).2 = _ at out
    rw [hn] at out
    exact division_finishes w x y out.symm
  have hb : (Term.flag .integer : Term AB .boolean).eval p g (x,y,()) = .ok true := rfl
  rw [nonzero,Code.result,Code.exec,hb,Run.expect_ok,if_pos rfl,Run.bind]
  cases hcase : (signedDiv.exec p fuel g (x,y,())).2 with
  | next => contradiction
  | _ => exact out

private theorem on_record (p fuel : ℕ) (a b : K) (h : f.profile.integer = false) :
    nonzero.result p fuel (link p fuel f) (a,b,()) = f.supplied.div a b := by
  have hb : (Term.flag .integer : Term AB .boolean).eval p (link p fuel f) (a,b,()) =
      .ok false := congrArg Except.ok h
  rw [nonzero,Code.result_guard_false _ _ hb,largerDiv,Code.result_guard_return]
  change (Code.guard (Γ := AB) (.flag .complex) .complexDiv
    (.ret (.binary .customDiv g₀ g₁))).result p fuel (link p fuel f) (a,b,()) = _
  rw [Code.result_guard_false _ _ (by rfl),Code.result_ret]
  rfl

private theorem run (p fuel : ℕ) (f : Frame K) (a b : K) :
    div.run p fuel (link p fuel f) (a,b,()) =
      (eql.run p fuel f (b,f.zero,()) >>= fun isZero =>
        if isZero then .error (.err .divisionByZero)
        else nonzero.result p fuel (link p fuel f) (a,b,())) := by
  change (Code.guard (.binary .eql g₁ .zero) (.err .divisionByZero) nonzero).result p fuel
    (link p fuel f) (a,b,()) = _
  rw [Code.result_guard_error]
  rfl

theorem integer_div (p fuel : ℕ) (hx : SignedFits w x) (hy : SignedFits w y) :
    (methods p fuel (signedFrame w)).div x y = signedDivision w x y := by
  change div.run _ _ _ _ = _
  rw [run,eql_correct]
  change (Except.ok (decide (y=0)) >>= fun isZero =>
    if isZero then Except.error (.err .divisionByZero)
    else nonzero.result p fuel (link p fuel (signedFrame w)) (x,y,())) = _
  simp only [ok_bind,decide_eq_true_eq]
  by_cases hz : y = 0
  · rw [if_pos hz,signedDivision,if_pos hz]
  rw [if_neg hz,on_integer p fuel hx hy hz]

theorem record_div (p fuel : ℕ) (a b : K) (h : f.profile.integer = false) :
    (methods p fuel f).div a b =
      (f.supplied.eql b f.supplied.zero >>= fun isZero =>
        if isZero then .error (.err .divisionByZero) else f.supplied.div a b) := by
  change div.run _ _ _ _ = _
  rw [run,eql_correct]
  simp only [on_record _ _ _ _ h,Frame.zero,h,Bool.false_eq_true,if_false]

def DivCorrect (proc : Method AB .data) : Prop :=
  (∀ p fuel w (x y : ℤ), SignedFits w x → SignedFits w y →
    proc.run p fuel (link p fuel (signedFrame w)) (x,y,()) = signedDivision w x y) ∧
  (∀ {K : Type} p fuel (f : Frame K) (a b : K), f.profile.integer = false →
    proc.run p fuel (link p fuel f) (a,b,()) =
      (f.supplied.eql b f.supplied.zero >>= fun isZero =>
        if isZero then .error (.err .divisionByZero) else f.supplied.div a b))

theorem div_correct : DivCorrect div :=
  ⟨fun p fuel _ _ _ => integer_div p fuel,fun {_} p fuel _ => record_div p fuel⟩

end AtgCheck.Zig.Family.Ops
