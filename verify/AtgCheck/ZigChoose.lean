import AtgCheck.ZigChooseStep

/-! The loop stops at the smaller of k and n-k. The coefficients
up to this point are nondecreasing. Thus an earlier failed cast to
usize implies the requested coefficient itself cannot fit. -/
namespace AtgCheck.Zig
open Kernels

namespace Choose
variable {p n i t k : ℕ}

theorem mono (hi : i ≤ t) (ht : t ≤ n / 2) : n.choose i ≤ n.choose t := by
  induction t, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left ht)

private def commit (v : Run (ℕ × ℕ × Store Choose) ℕ) : Store Choose × Result ℕ :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2.2,finish (r := .word) out.2)

private theorem loop (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (k t : ℕ) (ht : t ≤ n / 2)
    (i len : ℕ) (eq : i+len=t) (hc : Fits p (n.choose i)) :
    commit (Run.each (chooseIter.exec p fuel f) (List.range' i len)
      (n.choose i,t,n,k,())) = ((n,k,()),checkedWord p (n.choose t)) := by
  induction len generalizing i with
  | zero =>
    simp only [Nat.add_zero] at eq
    subst i
    rw [checkedWord_ok hc]
    rfl
  | succ len ih =>
    rw [List.range'_succ,Run.each,Run.enter,iteration hp hw hn (by omega) hc]
    by_cases h : Fits p (n.choose (i+1))
    · rw [checkedWord_ok h]
      exact ih (i+1) (by omega) h
    have he : ¬ Fits p (n.choose t) := fun u => h ((mono (by omega) ht).trans_lt u)
    rw [checkedWord_error h,checkedWord_error he]
    rfl

lemma small (hk : k ≤ n) : n.choose (min k (n-k)) = n.choose k := by
  rcases min_choice k (n-k) with e | e
  · rw [e]
  rw [e,Nat.choose_symm hk]

theorem execute (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (k : ℕ) :
    binomial.run p fuel f (n,k,()) = ((n,k,()),checkedWord p (n.choose k)) := by
  by_cases hk : k ≤ n
  · have hc : Fits p (n.choose 0) := by
      rw [Nat.choose_zero_right]
      exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'
    have ht : min k (n-k) ≤ n / 2 := by omega
    have h := loop hp hw hn fuel f k _ ht 0 (min k (n-k)) (by omega) hc
    rw [small hk,Nat.choose_zero_right] at h
    simp [binomial,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_zero,check_one hp,
      Cmp.eval,Bin.eval,hk,not_lt.mpr hk,Run.enter,Run.pop]
    simpa only [commit,Prod.mk.injEq] using h
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
    checkedWord_ok (show Fits p 0 by unfold Fits; positivity)]
  simp [binomial,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_zero,Cmp.eval,
    lt_of_not_ge hk,Run.bind,finish]

def Correct (fnc : Fn Choose .word) : Prop :=
  ∀ p fuel f (n k : ℕ), 0 < p → p ≤ 64 → Fits p n →
    let out := fnc.run p fuel f (n,k,())
    out = ((n,k,()),checkedWord p (n.choose k)) ∧
    ∀ x, out.2 = .ok x ↔ Fits p (n.choose k) ∧ x = n.choose k

theorem correct : Correct binomial := by
  intro p fuel f n k hp hw hn
  rw [execute hp hw hn]
  exact ⟨rfl,checkedWord_success _ _⟩

def link (p fuel : ℕ) (f : Imports) : Imports :=
  { f with binomial := fun n k => (binomial.run p fuel f (n,k,())).2 }

theorem call (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (k : ℕ) :
    (link p fuel f).binomial n k = checkedWord p (n.choose k) :=
  congrArg Prod.snd (execute hp hw hn fuel f k)

end Choose
end AtgCheck.Zig
