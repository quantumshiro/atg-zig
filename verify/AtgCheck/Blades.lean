import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Integral exterior multiplication and its transpose in the subset basis.
The two crossed factorizations return a fresh independent diagonal. -/
namespace AtgCheck.Motion
open Finset
variable {p d : ℕ}

abbrev Blade (p d : ℕ) := ↥(powersetCard d (univ : Finset (Fin p)))

theorem blade_count (p d : ℕ) : Fintype.card (Blade p d) = p.choose d := by
  simp [Blade]

theorem blade_ne (le : d ≤ p) : Nonempty (Blade p d) :=
  Fintype.card_pos_iff.mp ((blade_count p d).symm ▸ Nat.choose_pos le)

def phase (i : Fin p) (u : Finset (Fin p)) : ℤ := (-1)^((u.filter (· < i)).card)

lemma phase_sq (i : Fin p) (u : Finset (Fin p)) : phase i u * phase i u = 1 := by
  rw [phase,← mul_pow]
  simp

lemma phase_add {i j : Fin p} {u : Finset (Fin p)} (hu : j ∉ u) :
    phase i (insert j u) = if j < i then -phase i u else phase i u := by
  have h : j ∉ filter (· < i) u := by simp [hu]
  simp only [phase,filter_insert]
  split
  · rw [card_insert_of_notMem h,pow_succ,mul_neg_one]
  rfl

def create (i : Fin p) (u v : Finset (Fin p)) : ℤ :=
  if i ∉ u ∧ v = insert i u then phase i u else 0

lemma create_rev (i : Fin p) (u v : Finset (Fin p)) :
    create i u v = if i ∈ v ∧ u = v.erase i then phase i (v.erase i) else 0 := by
  have eq : i ∉ u ∧ v = insert i u ↔ i ∈ v ∧ u = v.erase i := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨mem_insert_self ..,(erase_insert h).symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨notMem_erase _ _,(insert_erase h).symm⟩
  simp only [create,eq]
  split
  · rename_i h
    rw [h.2]
  rfl

def up (i j : Fin p) (u v : Blade p d) :=
  ∑ w : Blade p (d+1), create i u.val w.val * create j v.val w.val

def down (i j : Fin p) (u v : Blade p d) :=
  ∑ w : Blade p (d-1), create j w.val u.val * create i w.val v.val

lemma up_eq (i j : Fin p) (u v : Blade p d) :
    up i j u v = if i ∉ u.val then phase i u.val * create j v.val (insert i u.val) else 0 := by
  unfold up
  split
  · rename_i h
    let w : Blade p (d+1) := ⟨insert i u.val,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_insert_of_notMem h,(mem_powersetCard.mp u.prop).2]⟩⟩
    rw [Fintype.sum_eq_single w]
    · rw [create,if_pos ⟨h,rfl⟩]
    intro z hz
    rw [create,if_neg (fun e => hz (Subtype.ext e.2)),zero_mul]
  rename_i h
  exact sum_eq_zero fun _ _ => by rw [create,if_neg (fun e => h e.1),zero_mul]

lemma down_eq (i j : Fin p) (u v : Blade p d) :
    down i j u v = if j ∈ u.val then
      phase j (u.val.erase j) * create i (u.val.erase j) v.val else 0 := by
  unfold down
  split
  · rename_i h
    let w : Blade p (d-1) := ⟨u.val.erase j,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_erase_of_mem h,(mem_powersetCard.mp u.prop).2]⟩⟩
    rw [Fintype.sum_eq_single w]
    · rw [create_rev,if_pos ⟨h,rfl⟩]
    intro z hz
    rw [create_rev,if_neg (fun e => hz (Subtype.ext e.2)),zero_mul]
  rename_i h
  exact sum_eq_zero fun _ _ => by rw [create_rev,if_neg (fun e => h e.1),zero_mul]


lemma cross {i j : Fin p} (hij : i ≠ j) {x : Finset (Fin p)} (hi : i ∉ x) (hj : j ∉ x) :
    phase i (insert j x) * phase j (insert i x) + phase j x * phase i x = 0 := by
  rw [phase_add hj,phase_add hi]
  rcases lt_or_gt_of_ne hij with h|h
  · rw [if_neg h.not_gt,if_pos h]
    ring
  rw [if_pos h,if_neg h.not_gt]
  ring

theorem anticommutator (i j : Fin p) (u v : Blade p d) :
    up i j u v + down i j u v = if i = j ∧ u = v then 1 else 0 := by
  rw [up_eq,down_eq,create_rev j,create]
  by_cases e : i = j
  · subst j
    by_cases h : i ∈ u.val
    · simp [h,insert_erase h,eq_comm (a := v),
        mul_ite,phase_sq]
    simp [h,erase_insert h,eq_comm (a := v),mul_ite,phase_sq]
  rw [if_neg (show ¬(i = j ∧ u = v) from fun h => e h.1),erase_insert_of_ne e]
  have a : j ∈ insert i u.val ↔ j ∈ u.val := by simp [Ne.symm e]
  have b : i ∈ u.val.erase j ↔ i ∈ u.val := by simp [e]
  simp only [a,b]
  by_cases hj : j ∈ u.val
  · by_cases hi : i ∈ u.val
    · simp [hi]
    by_cases ev : v.val = insert i (u.val.erase j)
    · simp only [hi,hj,ev,not_false_eq_true,and_self,if_true]
      have aux := cross e (show i ∉ u.val.erase j by simpa only [b] using hi)
        (notMem_erase _ _)
      rw [insert_erase hj] at aux
      exact aux
    simp [ev]
  simp [hj]

end AtgCheck.Motion
