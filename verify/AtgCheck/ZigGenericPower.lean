import AtgCheck.ZigExactOps
import Mathlib.Algebra.Group.Basic

/-! Correctness of binary exponentiation over an arbitrary monoid.
The representation need only respect successful products. The proof
also excludes traps and timeouts whenever multiplication does. -/
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}
variable [Monoid R] {allowed : Stop → Prop} {rep : K → R → Prop}
variable {op : K → K → Result K} {x r : K} {a b : R}

theorem consume_good (hm : Multiplies allowed rep op) (hx : rep x a) (hr : rep r b) (e : ℕ) :
    Good allowed rep (consume op x r e) (b * a^(e%2)) := by
  by_cases h : e%2 = 0
  · rw [consume,if_neg (not_not.mpr h),h,pow_zero,mul_one]
    exact hr
  rw [consume,if_pos h,show e%2 = 1 by omega,pow_one]
  exact hm hr hx

theorem square_good (hm : Multiplies allowed rep op) (hx : rep x a) (e : ℕ) :
    Good allowed rep (squareIfNeeded op x e) (if e = 0 then a else a*a) := by
  by_cases h : e = 0
  · rw [squareIfNeeded,if_neg (not_not.mpr h),if_pos h]
    exact hx
  rw [squareIfNeeded,if_pos h,if_neg h]
  exact hm hx hx

lemma powered (a b : R) (e : ℕ) :
    b * a^e = b * a^(e%2) * (if e/2 = 0 then a else a*a)^(e/2) := by
  have hs : (if e/2 = 0 then a else a*a)^(e/2) = a^(2*(e/2)) := by
    by_cases h : e/2 = 0
    · simp [h]
    rw [if_neg h,pow_mul,pow_two]
  rw [hs,mul_assoc,← pow_add,Nat.mod_add_div]

theorem products_good (hm : Multiplies allowed rep op) (hx : rep x a) (hr : rep r b) (e : ℕ) :
    Good allowed rep (products op x r e) (b * a^e) := by
  induction e using Nat.strong_induction_on generalizing a b x r with
  | h e ih =>
    by_cases hz : e = 0
    · rw [hz,products,dif_pos rfl,pow_zero,mul_one]
      exact hr
    rw [products,dif_neg hz,powered]
    refine (consume_good hm hx hr e).bind ?_
    intro r' hr'
    refine (square_good hm hx (e/2)).bind ?_
    intro x' hx'
    exact ih (e/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)) hx' hr'

theorem methods_pow_good {n : ℕ} (hp : 1 < p) (hf : p ≤ fuel) (hn : Fits p n)
    (hm : Multiplies allowed rep (methods p fuel f).mul)
    (h1 : rep (methods p fuel f).one 1) (hx : rep x a) :
    Good allowed rep ((methods p fuel f).pow x n) (a^n) := by
  rw [methods_pow hp hf _ _ hn]
  simpa only [one_mul] using products_good hm hx h1 n

def PowCorrect (proc : Method Base .data) : Prop :=
  ∀ {K : Type} p fuel (f : Frame K) (x : K) (n : ℕ), 1 < p → p ≤ fuel → Fits p n →
    let out := proc.run p fuel (link p fuel f) (x,n,())
    out = products (methods p fuel f).mul x (methods p fuel f).one n ∧
    ∀ {R : Type} [Monoid R] (allowed : Stop → Prop) (rep : K → R → Prop) (a : R),
      Multiplies allowed rep (methods p fuel f).mul → rep (methods p fuel f).one 1 →
      rep x a → Good allowed rep out (a^n)

theorem pow_correct : PowCorrect pow := by
  intro K p fuel f x n hp hf hn
  exact ⟨methods_pow hp hf f x hn,fun {_} _ _ _ _ => methods_pow_good hp hf hn⟩

end AtgCheck.Zig.Family.Ops
