import AtgCheck.ZigGenericPowerStep

/-! An unbounded specification for the ordered, fallible products
in Ops.pow. A budget of one iteration per exponent bit realizes this
specification for every operand, including failures of either product. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}

def products (mul : K → K → Result K) (x r : K) (e : ℕ) : Result K :=
  if h : e = 0 then .ok r else do
    let y ← consume mul x r e
    let z ← squareIfNeeded mul x (e/2)
    products mul z y (e/2)
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

lemma shift_fit {w e : ℕ} (h : Fits (w+1) e) : Fits w (e/2) := by
  unfold Fits at *
  rw [pow_succ] at h
  omega

def repeated (p cap fuel : ℕ) (f : Frame K) (base : K) (n : ℕ)
    (x r : K) (e : ℕ) : Result K :=
  Scalar.returned (Run.bind
    (Run.repeatWhile (fun s => live.eval p f s) (step.exec p cap f) Run.pure fuel
      (state base n x r e)) ((Code.ret (r := .data) g₁ : Code .data Power).exec p cap f)).2

lemma repeated_zero (p cap fuel : ℕ) (f : Frame K) (base : K) (n : ℕ) (x r : K) :
    repeated p cap fuel f base n x r 0 = .ok r := by
  have h := live_eval p f base n x r 0
  rw [decide_eq_false (not_not.mpr rfl)] at h
  rw [repeated,Run.repeatWhile_false (fun s => live.eval p f s) _ _ (s := state base n x r 0) h]
  rfl

theorem repeated_eq (hp : 1 < p) (cap fuel : ℕ) (f : Frame K) (base : K) (n : ℕ)
    (x r : K) (e : ℕ) (he : Fits fuel e) :
    repeated p cap fuel f base n x r e = products f.mul x r e := by
  induction fuel generalizing x r e with
  | zero =>
    have hz : e = 0 := by unfold Fits at he; omega
    rw [hz,repeated_zero,products,dif_pos rfl]
  | succ fuel ih =>
    by_cases hz : e = 0
    · rw [hz,repeated_zero,products,dif_pos rfl]
    have test := live_eval p f base n x r e
    rw [decide_eq_true hz] at test
    rw [repeated,Run.repeatWhile_true (fun s => live.eval p f s) _ _ (s := state base n x r e) test,
      step_exec hp,products,dif_neg hz]
    cases h1 : consume f.mul x r e with
    | error => rfl
    | ok y =>
      rw [Run.expect_ok,ok_bind]
      cases h2 : squareIfNeeded f.mul x (e/2) with
      | error => rfl
      | ok z => exact ih z y (e/2) (shift_fit he)

theorem pow_run (hp : 1 < p) (fuel : ℕ) (f : Frame K) (base : K) (n : ℕ)
    (hn : Fits fuel n) :
    pow.run p fuel f (base,n,()) = products f.mul base f.one n := by
  rw [pow,Method.run]
  change (Code.decl (Γ := Base) "x" false g₀ _).result p fuel f (base,n,()) = _
  simp only [Code.result_decl,Term.eval,Slot.get,ok_bind]
  exact repeated_eq hp fuel fuel f base n base f.one n hn

theorem methods_pow (hp : 1 < p) (hf : p ≤ fuel) (f : Frame K) (base : K) {n : ℕ}
    (hn : Fits p n) : (methods p fuel f).pow base n =
      products (methods p fuel f).mul base (methods p fuel f).one n :=
  pow_run hp fuel (link p fuel f) base n (hn.trans_le (Nat.pow_le_pow_right (by decide) hf))

end AtgCheck.Zig.Family.Ops
