import AtgCheck.ConstructBias

/-! The kernel checker consumes the actual list of packed naturals emitted
by Zig. Testing all integer masks is sufficient for all vector characters. -/
namespace AtgCheck.Walsh
open Finset

def unpack (h x : ℕ) : Sample h := fun i => if x.testBit i then 1 else 0
def parity : ℕ → ℕ → ℤ
  | 0,_ => 1
  | h+1,x => if x%2=0 then parity h (x/2) else -parity h (x/2)

def imbalance (h : ℕ) (l : List ℕ) (x : ℕ) :=
  (l.map fun y => parity h (x &&& y)).sum

def passes (h : ℕ) (l : List ℕ) (bound : ℕ) : Bool :=
  (List.range (2^h-1)).all fun j => decide ((imbalance h l (j+1)).natAbs ≤ bound)

theorem covers (h : ℕ) : Function.Bijective (fun x : Fin (2^h) => unpack h x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Sample,Bits,ZMod.card]⟩
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<h
  · have a := congrFun eq ⟨i,hi⟩
    simp only [unpack] at a
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  have u := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le u),Nat.testBit_lt_two_pow (y.isLt.trans_le u)]

theorem decoded (h x y : ℕ) :
    (parity h (x &&& y):ℝ) = wave (unpack h x) (unpack h y) := by
  induction h generalizing x y with
  | zero => simp [parity,wave,dot,sign]
  | succ h ih =>
    have d : dot (unpack (h+1) x) (unpack (h+1) y) =
        unpack (h+1) x 0 * unpack (h+1) y 0 + dot (unpack h (x/2)) (unpack h (y/2)) := by
      simp only [dot,Fin.sum_univ_succ,unpack,Fin.val_succ,Nat.testBit_succ]
    have q : (x &&& y)/2 = x/2 &&& y/2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [← Nat.testBit_succ,Nat.testBit_and]
    have b : (x &&& y)%2 = 0 ↔ (x.testBit 0 && y.testBit 0) = false := by
      rw [← Nat.testBit_and,Nat.testBit_zero]
      simp only [decide_eq_false_iff_not];omega
    rw [parity,q,wave,d,sign_plus,← wave,← ih]
    simp only [b,unpack,Fin.val_zero]
    rcases Bool.eq_false_or_eq_true (x.testBit 0) with hx|hx <;>
      rcases Bool.eq_false_or_eq_true (y.testBit 0) with hy|hy <;> simp [hx,hy,sign]

theorem certified {h bound r : ℕ} {l : List ℕ} (hc : passes h l bound = true)
    (hn : bound*r ≤ l.length) : Bias.Good r nonconstant (l.map (unpack h)) := by
  intro b
  obtain ⟨x,hx⟩ := (covers h).2 b.val
  change unpack h x.val = b.val at hx
  have nz : x.val ≠ 0 := by
    intro z
    apply b.property
    rw [← hx,z]
    ext i
    simp [unpack]
  have u := List.all_eq_true.mp hc (x.val-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ x.val),decide_eq_true_eq] at u
  have v : ((imbalance h l x.val).natAbs:ℝ) * r ≤ l.length :=
    by exact_mod_cast (Nat.mul_le_mul_right r u).trans hn
  simp only [Nat.cast_natAbs,Int.cast_abs,imbalance,Int.cast_list_sum,List.map_map,
    Function.comp_def,decoded,hx] at v
  simpa only [List.map_map,Function.comp_def,nonconstant,List.length_map] using v

end AtgCheck.Walsh
