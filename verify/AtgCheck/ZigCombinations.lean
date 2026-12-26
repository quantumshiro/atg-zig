import AtgCheck.ZigSubsetKernels
import Mathlib.Data.List.Range
import Mathlib.Data.List.Lex

/-! Lexicographic ranks of increasing subsets of the half-open
interval [l,n). The block starting with x has size C(n-x-1,k).
The difference of binomial coefficients counts all earlier blocks. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def Good (n l : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => l ≤ x ∧ x < n ∧ Good n (x+1) xs

instance instGood (n l : ℕ) (xs : List ℕ) : Decidable (Good n l xs) := by
  induction xs generalizing l with
  | nil => exact isTrue trivial
  | cons x xs ih =>
    haveI := ih (x+1)
    rw [Good]
    infer_instance

def skip (n l k x : ℕ) := (n-l).choose k - (n-x).choose k

def rank (n l : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => skip n l (xs.length+1) x + rank n (x+1) xs

theorem increasing (n l : ℕ) (xs : List ℕ) :
    Good n l xs ↔ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, l ≤ x ∧ x < n := by
  induction xs generalizing l with
  | nil => simp [Good]
  | cons x xs ih =>
    rw [Good,ih,List.pairwise_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨a,b,g,w⟩
      exact ⟨⟨fun i m => (w i m).1,g⟩,⟨a,b⟩,fun i m => ⟨by have := (w i m).1; omega,(w i m).2⟩⟩
    rintro ⟨⟨h,g⟩,⟨a,b⟩,w⟩
    exact ⟨a,b,g,fun i m => ⟨h i m,(w i m).2⟩⟩

theorem Good.weaken (g : Good n l xs) (h : i ≤ l) : Good n i xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨h.trans g.1,g.2⟩

theorem Good.length_bound (g : Good n l xs) : xs.length ≤ n-l := by
  induction xs generalizing l with
  | nil => simp
  | cons x xs ih =>
    rw [Good] at g
    have := ih g.2.2
    simp only [List.length_cons]
    omega

theorem partition (hx : x < n) (k : ℕ) :
    (n-x).choose (k+1) =
      (n-(x+1)).choose k + (n-(x+1)).choose (k+1) := by
  rw [show n-x = n-(x+1)+1 by omega,Nat.choose_succ_succ']

theorem first_le (h : l ≤ x) (k : ℕ) :
    (n-x).choose k ≤ (n-l).choose k := Nat.choose_le_choose _ (by omega)

theorem room (h : l ≤ x) (hx : x < n) (k : ℕ) :
    skip n l (k+1) x + (n-(x+1)).choose k ≤ (n-l).choose (k+1) := by
  have a := first_le (n := n) h (k+1)
  have b := partition hx k
  unfold skip
  omega

theorem Good.rank_bound (g : Good n l xs) :
    rank n l xs < (n-l).choose xs.length := by
  induction xs generalizing l with
  | nil => simp [rank]
  | cons x xs ih =>
    rw [Good] at g
    exact (Nat.add_lt_add_left (ih g.2.2) (skip n l (xs.length+1) x)).trans_le
      (room g.1 g.2.1 _)

theorem first_lt (gx : Good n l (x::xs))
    (h : x < y) (len : xs.length = ys.length) :
    rank n l (x::xs) < rank n l (y::ys) := by
  rw [Good] at gx
  have a := first_le (n := n) gx.1 (xs.length+1)
  have b := partition gx.2.1 xs.length
  have c := first_le (n := n) (show x+1 ≤ y from h) (xs.length+1)
  have d := gx.2.2.rank_bound
  rw [rank,rank,← len]
  unfold skip
  omega

theorem lex (gx : Good n l xs) (gy : Good n l ys) (len : xs.length = ys.length) :
    rank n l xs < rank n l ys ↔ xs < ys := by
  induction xs generalizing l ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have e := Nat.succ.inj len
      rcases lt_trichotomy x y with h | h | h
      · exact iff_of_true (first_lt gx h e) (List.cons_lt_cons_iff.mpr (.inl h))
      · subst y
        rw [Good] at gx gy
        rw [rank,rank,e,List.cons_lt_cons_iff,Nat.add_lt_add_iff_left,ih gx.2.2 gy.2.2 e]
        simp
      exact iff_of_false (not_lt.mpr (first_lt gy h e.symm).le)
        (not_lt.mpr (List.cons_lt_cons_iff.mpr (.inl h)).le)

theorem unique (gx : Good n l xs) (gy : Good n l ys) (len : xs.length = ys.length)
    (eq : rank n l xs = rank n l ys) : xs = ys := by
  rcases lt_trichotomy xs ys with h | h | h
  · exact ((lex gx gy len).mpr h).ne eq |>.elim
  · exact h
  exact ((lex gy gx len.symm).mpr h).ne eq.symm |>.elim

end Combinations
end AtgCheck.Zig
