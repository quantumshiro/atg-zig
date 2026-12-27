import AtgCheck.IslandLimit

/-! Allocate the same number of graph blocks to every cell.
All descriptors share the public bounds L and peak. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

def levels (i L peak : ℕ) := if peak=0 then i else min i (Nat.log 2 (L/peak))
def groups (i L peak : ℕ) := 2^levels i L peak
def width (i L peak : ℕ) := 2^(i-levels i L peak)

variable {i L peak R : ℕ}
lemma split (i L peak : ℕ) : width i L peak * groups i L peak = 2^i := by
  unfold width groups
  rw [←pow_add,Nat.sub_add_cancel (show levels i L peak ≤ i by unfold levels;split <;> omega)]

theorem balance (h : peak ≤ L) (i : ℕ) : groups i L peak * peak ≤ L := by
  by_cases p : peak=0
  · simp [p]
  have pos : 0<peak := by omega
  have unit := (Nat.le_div_iff_mul_le pos).mpr (show 1*peak ≤ L by simpa)
  apply (Nat.le_div_iff_mul_le pos).mp
  unfold groups levels
  rw [if_neg p]
  exact (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans
    (Nat.pow_log_le_self 2 (show L/peak≠0 by omega))

theorem growth (hr : 0 < R) (h : 2^i*peak ≤ R*L) : width i L peak ≤ 2*R := by
  by_cases p : levels i L peak = i
  · rw [width,p,Nat.sub_self,pow_zero]
    omega
  have z : 0<peak := Nat.pos_of_ne_zero (fun e => p (by simp [levels,e]))
  have t : levels i L peak = Nat.log 2 (L/peak) := by
    unfold levels at *
    split_ifs at * <;> omega
  have big := (Nat.div_lt_iff_lt_mul z).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (L/peak))
  rw [← t,pow_succ] at big
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0<groups i L peak by unfold groups;positivity) z)
  rw [←mul_assoc,split]
  apply h.trans
  exact (Nat.mul_le_mul_left R big.le).trans_eq (by unfold groups;ring)

end AtgCheck.Islands
