import AtgCheck.ZigTrialDivision

/-! Every u32 input is decided in at most 32,767 source iterations.
The mathematical target is Mathlib's predicate Nat.Prime. -/
namespace AtgCheck.Zig.Family.Trial
variable {K : Type} {n d p fuel : ℕ}

def repeated (p cap fuel : ℕ) (f : Frame K) (d n : ℕ) : Result Bool :=
  Scalar.returned (Run.bind (Run.repeatWhile (fun s => live.eval p f s)
    (test.exec p cap f) (step.exec p cap f) fuel (d,n,()))
      ((Code.ret (.bool true) : Code .boolean DN).exec p cap f)).2

theorem repeated_eq (p cap fuel : ℕ) (f : Frame K) (h : Fits 32 n) (h2 : 2 ≤ n)
    (ho : n%2 = 1) (hd : 2 ≤ d) (hod : d%2 = 1) (hb : Before n d)
    (enough : n.sqrt < d+2*fuel) : repeated p cap fuel f d n = .ok (decide n.Prime) := by
  induction fuel generalizing d with
  | zero =>
    have he : n.sqrt < d := by omega
    have hp : n.Prime := Nat.prime_def_le_sqrt.mpr ⟨h2,fun j hj hl => hb j hj (hl.trans_lt he)⟩
    have test' := live_eq p f n (show 0 < d by omega)
    rw [decide_eq_false he.not_ge] at test'
    rw [repeated,Run.repeatWhile_false (fun s => live.eval p f s) _ _ (s := (d,n,())) test',
      decide_eq_true hp]
    rfl
  | succ fuel ih =>
    have hpos : 0 < d := by omega
    have test' := live_eq p f n hpos
    rcases le_or_gt d n.sqrt with he | he
    · rw [decide_eq_true he] at test'
      rw [repeated,Run.repeatWhile_true (fun s => live.eval p f s) _ _ (s := (d,n,())) test',
        test_eq p cap f n hpos]
      by_cases hv : d ∣ n
      · have hp : ¬ n.Prime := fun pr => (Nat.prime_def_le_sqrt.mp pr).2 d hd he hv
        rw [if_pos hv,decide_eq_false hp]
        rfl
      rw [if_neg hv,Run.step_next,step_eq _ _ _ h he,Run.bind_next]
      exact ih (show 2 ≤ d+2 by omega) (by omega) (advance ho hod hb hv) (by omega)
    have hp : n.Prime := Nat.prime_def_le_sqrt.mpr ⟨h2,fun j hj hl => hb j hj (hl.trans_lt he)⟩
    rw [decide_eq_false he.not_ge] at test'
    rw [repeated,Run.repeatWhile_false (fun s => live.eval p f s) _ _ (s := (d,n,())) test',
      decide_eq_true hp]
    rfl

lemma quick (h : n < 2 ∨ n%2 = 0) : n = 2 ↔ n.Prime := by
  constructor
  · rintro rfl
    exact Nat.prime_two
  intro hp
  have hl := hp.two_le
  have ho := hp.eq_two_or_odd
  omega

def IsPrimeCorrect (proc : Method N .boolean) : Prop :=
  ∀ {K : Type} p fuel (f : Frame K) (n : ℕ), Fits 32 n → 32767 ≤ fuel →
    proc.run p fuel f (n,()) = .ok (decide n.Prime)

theorem isPrime_correct : IsPrimeCorrect isPrime := by
  intro K p fuel f n h enough
  simp only [isPrime,Method.run,Code.result_guard_return,guard_eq,ok_bind,decide_eq_true_eq]
  by_cases hc : n < 2 ∨ n%2 = 0
  · simp only [if_pos hc,Term.eval,Slot.get,ok_bind,check2,Binary.eval,Cmp.eval,quick hc]
  rw [if_neg hc,Code.result_decl,Term.eval,check3,ok_bind]
  have h2 : 2 ≤ n := by omega
  have ho : n%2 = 1 := by omega
  have hu := bounded h
  exact repeated_eq p fuel fuel f h h2 ho (by decide : 2 ≤ 3) (by decide) (start ho) (by omega)

end AtgCheck.Zig.Family.Trial
