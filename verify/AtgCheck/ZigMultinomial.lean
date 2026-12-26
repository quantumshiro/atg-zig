import AtgCheck.ZigMultinomialValue

/-! All-input execution under the source-linked binomial call.
The result fits if and only if both total length and multinomial
coefficient fit. This includes empty lists and zero counts. -/
namespace AtgCheck.Zig
open Kernels

namespace Multinomial
variable {p : ℕ}

def pack (p n r : ℕ) : Result ℕ :=
  if n < 2^p ∧ r < 2^p then .ok r else .error (.err .overflow)

private def commit (v : Run (ℕ × ℕ × Store Multinomial) ℕ) :
    Store Multinomial × Result ℕ :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2.2,finish (r := .word) out.2)

private theorem loop (hp : 0 < p) (hw : p ≤ 64) (fuel : ℕ) (f : Imports)
    (xs ys : List ℕ) (n r : ℕ) (hn : Fits p n) (hr : 0 < r) (h : Fits p r) :
    commit (Run.each (multiIter.exec p fuel (Choose.link p fuel f)) xs (r,n,ys,())) =
      ((ys,()),pack p (n+xs.sum) (r*ways n xs)) := by
  induction xs generalizing n r with
  | nil =>
    unfold Fits at hn h
    rw [ways,mul_one,List.sum_nil,add_zero,pack,if_pos (And.intro hn h)]
    rfl
  | cons k xs ih =>
    rw [Run.each,Run.enter,iteration hp hw hr,step,ways,List.sum_cons,← add_assoc,← mul_assoc]
    by_cases u : n+k < 2^p
    · rw [if_pos u]
      by_cases v : r*(n+k).choose k < 2^p
      · rw [if_pos v]
        exact ih _ _ u (Nat.mul_pos hr (Nat.choose_pos (by omega))) v
      have q : ¬ (n+k+xs.sum < 2^p ∧ r*(n+k).choose k * ways (n+k) xs < 2^p) :=
        fun e => v ((Nat.le_mul_of_pos_right _ (positive (n+k) xs)).trans_lt e.2)
      rw [if_neg v,pack,if_neg q]
      rfl
    rw [if_neg u,pack,if_neg (by omega)]
    rfl

theorem execute (hp : 0 < p) (hw : p ≤ 64) (fuel : ℕ) (f : Imports) (xs : List ℕ) :
    multinomial.run p fuel (Choose.link p fuel f) (xs,()) =
      ((xs,()),pack p xs.sum xs.multinomial) := by
  have he := loop hp hw fuel f xs xs 0 1 (by unfold Fits; positivity) Nat.one_pos
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne')
  rw [zero_add,one_mul,mathlib] at he
  simp [multinomial,Fn.run,Cmd.exec,Expr.eval,Ref.read,check_zero,check_one hp,
    Run.enter,Run.pop]
  simpa only [commit,Prod.mk.injEq] using he

theorem success (p : ℕ) (xs : List ℕ) (x : ℕ) :
    pack p xs.sum xs.multinomial = .ok x ↔
      Fits p xs.sum ∧ Fits p xs.multinomial ∧ x = xs.sum.factorial / divisor xs := by
  rw [← quotient,mathlib,pack]
  split <;> simp_all [Fits,eq_comm]

def Correct (fnc : Fn Multinomial .word) : Prop :=
  ∀ p fuel f (xs : List ℕ), 0 < p → p ≤ 64 →
    let out := fnc.run p fuel (Choose.link p fuel f) (xs,())
    out = ((xs,()),pack p xs.sum xs.multinomial) ∧
    ∀ x, out.2 = .ok x ↔
      Fits p xs.sum ∧ Fits p xs.multinomial ∧ x = xs.sum.factorial / divisor xs

theorem correct : Correct multinomial := by
  intro p fuel f xs hp hw
  rw [execute hp hw]
  exact ⟨rfl,success p xs⟩

end Multinomial
end AtgCheck.Zig
