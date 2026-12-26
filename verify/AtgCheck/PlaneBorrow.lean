import AtgCheck.PlaneBinary

/-! Binary digits without expanding gaps between signed powers of two.
Coefficients have been aligned with the sign of the whole entry. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}
variable {d : ℕ → ℤ}

def Regular (d : ℕ → ℤ) : Prop := ∀ i, -1≤d i ∧ d i≤1

def value (d : ℕ → ℤ) (n) := ∑ i ∈ range n, (2:ℤ)^i*d i

def next (v : ℤ) (b : Bool) := if v=0 then b else decide (v<0)

def borrow (d : ℕ → ℤ) : ℕ → Bool
  | 0 => false
  | n+1 => next (d n) (borrow d n)

def bit (d : ℕ → ℤ) (i : ℕ) := xor (decide (d i ≠ 0)) (borrow d i)

lemma balance {v : ℤ} (hv : -1≤v ∧ v≤1) (b : Bool) :
    ((xor (decide (v ≠ 0)) b).toNat:ℤ) = v - b.toNat + 2*(next v b).toNat := by
  have t : v = -1 ∨ v=0 ∨ v=1 := by omega
  rcases t with rfl|rfl|rfl <;> cases b <;> decide

theorem amount (hd : Regular d) (n) :
    (decode (bit d) n:ℤ) = value d n + (2:ℤ)^n*(borrow d n).toNat := by
  induction n with
  | zero => simp [value,decode,borrow]
  | succ n ih =>
    rw [show decode (bit d) (n+1) = decode (bit d) n + 2^n*(bit d n).toNat by
      rw [decode,decode,sum_range_succ],Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ih,value,value,sum_range_succ,borrow,pow_succ]
    rw [bit,balance (hd n)]
    ring

theorem from_signed (hd : Regular d) (pos : 0≤value d n) (i : ℕ) (p : i<n) :
    (value d n).natAbs.testBit i = bit d i := by
  have e := amount hd n
  have z : borrow d n = false := by
    have b : (decode (bit d) n:ℤ)<2^n := by exact_mod_cast short (bit d) n
    cases q : borrow d n
    · rfl
    · rw [q,Bool.toNat_true,Nat.cast_one,mul_one] at e
      linarith
  rw [z,Bool.toNat_false,Nat.cast_zero,mul_zero,add_zero] at e
  rw [← e,Int.natAbs_natCast]
  exact digit _ p

theorem gap (d : ℕ → ℤ) (le : j ≤ i) (empty : ∀ k, j≤k → k < i → d k=0) :
    borrow d i = borrow d j := by
  induction i, le using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [borrow,next,if_pos (empty _ hi (by omega))]
    exact ih (fun k hk e => empty k hk (by omega))

theorem previous (last : j < i) (nz : d j ≠ 0)
    (empty : ∀ k, j<k → k < i → d k=0) :
    borrow d i = decide (d j<0) := by
  rw [gap d (j:=j+1) last empty,borrow,next,if_neg nz]

theorem none (zero : ∀ j < i, d j=0) : borrow d i = false := by
  rw [gap d (Nat.zero_le _) (fun k _ h => zero k h),borrow]

end AtgCheck.Planes
