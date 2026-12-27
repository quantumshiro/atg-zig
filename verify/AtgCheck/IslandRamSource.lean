import AtgCheck.IslandRamProgram

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A layout for arbitrary permutations of pin bits and arbitrary
bit positions at message endpoints. Singleton runs always suffice.
Longer contiguous runs are covered by Fields.assembled. -/

inductive Source (b : ℕ)
  | pin (addr : ℕ) (position : Fin b)
  | fixed (value : Bool)

namespace Source
variable {b slot one : ℕ} {m : Mem}

def signal (m : Mem) : Source b → Bool
  | .pin addr i => (m addr).testBit (b-1-i.val)
  | .fixed v => v

def legal (slot : ℕ) (m : Mem) : Source b → Prop
  | .pin addr _ => addr ≠ slot ∧ m addr < 2^b
  | .fixed _ => True

def span (one addr : ℕ) (i : Fin b) : Span :=
  ⟨addr,b-1-i.val,1,one⟩

def piece (one : ℕ) : Source b → Piece
  | .pin addr i => .span (span one addr i)
  | .fixed v => .fixed [v]

lemma single (addr : ℕ) (i : Fin b) :
    Fields.digits m [piece one (.pin addr i)] = [signal m (.pin addr i)] := by
  apply Word.inject
  · simp [Fields.digits,piece,span]
  rw [piece,Fields.binary]
  simp only [Fields.constant,Fields.dynamic,Fields.size,Word.binary,List.length_nil,pow_zero,
    mul_one,add_zero,zero_add]
  rw [Span.read,span,signal,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_two_eq_zero_or_one (m addr / 2^(b-1-i.val))
  change (m addr / 2^(b-1-i.val)) % 2 = (decide (_ % 2 = 1)).toNat
  rcases h with h | h <;> simp [h]

lemma assembled (xs : List (Source b)) :
    Fields.digits m (xs.map (piece one)) = xs.map (signal m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fixed v => simp [piece,Fields.digits,ih,signal]
    | pin a i =>
      have u := single (one:=one) (m:=m) a i
      rw [piece,Fields.digits,Fields.digits,List.append_nil] at u
      rw [List.map_cons,List.map_cons,piece,Fields.digits,u,ih,List.singleton_append]

lemma valid (xs : List (Source b)) (p : one ≠ slot ∧ m one = 1)
    (w : ∀ x ∈ xs, legal slot m x) :
    Fields.Valid b slot m (xs.map (piece one)) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
    have t := ih fun i h => w i (List.mem_cons_of_mem x h)
    have u := w x (List.mem_cons_self ..)
    cases x with
    | fixed v => exact t
    | pin a i =>
      exact ⟨⟨show b-1-i.val+1≤b by omega,u.1,u.2,fun _ => p⟩,t⟩

lemma width (xs : List (Source b)) : Fields.size (xs.map (piece one)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [piece,Fields.size,span,ih,add_comm]

theorem exposed {i : Fin b} {p : ℕ} {w : Fin b → Bool}
    (h : m p = (Word.code w).val) : signal m (.pin p i) = w i := by
  rw [signal,h,Word.read]

end Source
end AtgCheck.IslandRam
