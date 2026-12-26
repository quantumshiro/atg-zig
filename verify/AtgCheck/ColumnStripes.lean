import AtgCheck.ColumnPass

/-! A fixed transpose turns intervals into residue classes. Every
threshold population in two stripes differs by at most one per
original column. This is the key nonrecursive estimate. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

def col (r : ℕ) (i : Fin n) := i.val/r
def stripe (s : ℕ) (i : Fin n) := i.val%s
def slot (i : Fin r) (a : Fin s) : Fin (r*s) := finProdFinEquiv (i,a)

lemma slot_val (i : Fin r) (a : Fin s) :
    (slot i a).val = a.val + s*i.val := finProdFinEquiv_apply_val _

lemma stripe_slot (i : Fin r) (a : Fin s) : stripe s (slot i a) = a.val := by
  rw [stripe, slot_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

lemma slot_lt {i j : Fin r} (h : i < j) (a b : Fin s) :
    slot i a < slot j b := by
  rw [Fin.lt_def,slot_val,slot_val]
  have t := Nat.mul_le_mul_left s (show i.val+1 ≤ j.val from h)
  rw [Nat.mul_add,mul_one] at t
  omega

lemma slot_mono (a : Fin s) : Monotone (fun i : Fin r => slot i a) := by
  intro i j h
  rcases h.eq_or_lt with e|l
  · rw [e]
  exact (slot_lt l a a).le

def flag (t x : R) := if x ≤ t then (1:ℕ) else 0
def pop (x : Fin (r*s) → R) (t : R) (a : Fin s) := ∑ i, flag t (x (slot i a))

lemma pop_all (x : Fin (r*s) → R) (t : R) (a : Fin s) :
    pop x t a = ∑ k, if stripe s k = a.val then flag t (x k) else 0 := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=r) (n:=s)),Fintype.sum_prod_type,pop]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ∑ b : Fin s, if stripe s (slot i b) = a.val then flag t (x (slot i b)) else 0
  simp [stripe_slot,← Fin.ext_iff]

variable {x y : Fin (r*s) → R}

lemma preserve (h : Pass (stripe s) x y) (t : R) (a : Fin s) : pop y t a = pop x t a := by
  obtain ⟨e,g,w⟩ := h.perm
  rw [pop_all,pop_all,← Equiv.sum_comp e (fun k => if stripe s k = a.val then flag t (x k) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [g,w]

lemma lift_count {m : ℕ} (f g : Fin (m+1) → ℕ) (unit : f 0 ≤ 1)
    (next : ∀ i : Fin m, f i.succ ≤ g i.castSucc) :
    (∑ i, f i) ≤ (∑ i,g i) + 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc g]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => next i)
  omega

variable {m : ℕ}
def index (c : Fin s) (i : Fin m) (a : Fin s) :=
  slot (finProdFinEquiv (c,i)) a

lemma index_col (c : Fin s) (i : Fin m) (a : Fin s) :
    col (s*m) (index c i a) = c.val := by
  have pos : 0 < s*m := Nat.mul_pos (Nat.zero_lt_of_lt c.isLt) (Nat.zero_lt_of_lt i.isLt)
  have lt : a.val + s*i.val < s*m := by
    have le := Nat.mul_le_mul_left s i.isLt
    rw [Nat.mul_succ] at le
    omega
  rw [col,index,slot_val,finProdFinEquiv_apply_val,mul_add,← mul_assoc,← add_assoc,
    Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add]

lemma sum_extra (f g : Fin s → ℕ) (h : ∀ i, f i ≤ g i + 1) :
    (∑ i,f i) ≤ (∑ i,g i) + s := by
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    using (Finset.sum_le_sum (s:=univ) fun i _ => h i)

lemma spread {w x' : Fin (s*m*s) → R} (h : Pass (col (s*m)) w x')
    (t : R) (a b : Fin s) : pop x' t a ≤ pop x' t b + s := by
  cases m with
  | zero => simp [pop]
  | succ m =>
    rw [pop,pop,← Equiv.sum_comp (finProdFinEquiv (m:=s) (n:=m+1)),
      ← Equiv.sum_comp (finProdFinEquiv (m:=s) (n:=m+1)) (fun i => flag t (x' (slot i b))),
      Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_extra _ _ fun c => ?_
    apply lift_count _ _ (by unfold flag; split <;> omega)
    intro i
    have ord : index c i.castSucc b < index c i.succ a := by
      apply slot_lt
      rw [Fin.lt_def,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
      simp
    have le := h.sorted _ _ ord.le ((index_col ..).trans (index_col ..).symm)
    change flag t (x' (index c i.succ a)) ≤ flag t (x' (index c i.castSucc b))
    unfold flag
    split
    · rename_i yes
      rw [if_pos (le.trans yes)]
    · exact Nat.zero_le _

end AtgCheck.Column
