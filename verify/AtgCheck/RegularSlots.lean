import AtgCheck.TaskContract

/-! A regularity construction on a directed multigraph. Number
unused outgoing and incoming ports in vertex order, allowing empty
intervals at saturated vertices. -/
noncomputable section
namespace AtgCheck.Regular
open Finset
open scoped Classical

variable {n : ℕ} (a : Fin n → ℕ)

abbrev Slot := Σ i, Fin (a i)
def first (i : Fin n) := ∑ j ∈ Iio i, a j
def after (i : Fin n) := first a i + a i

lemma before {i j : Fin n} (h : i < j) : after a i ≤ first a j := by
  rw [after,first,sum_Iio_add_eq_sum_Iic]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt h))
    (fun _ _ _ => Nat.zero_le _)

lemma upper (i : Fin n) : after a i ≤ ∑ j, a j := by
  rw [after,first,sum_Iio_add_eq_sum_Iic]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def rank (p : Slot a) : ℕ := first a p.1 + p.2.val

lemma interval (p : Slot a) : first a p.1 ≤ rank a p ∧ rank a p < after a p.1 :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left p.2.isLt _⟩

theorem injective : Function.Injective (rank a) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨lx,ux⟩ := interval a ⟨i,u⟩
  obtain ⟨ly,uy⟩ := interval a ⟨j,v⟩
  change rank a _ < after a i at ux
  change rank a _ < after a j at uy
  change first a i ≤ rank a _ at lx
  change first a j ≤ rank a _ at ly
  rcases lt_trichotomy i j with e|rfl|e
  · exact False.elim ((ux.trans_le ((before a e).trans ly)).ne h)
  · have t : u = v := Fin.ext (Nat.add_left_cancel h)
    cases t
    rfl
  exact False.elim ((uy.trans_le ((before a e).trans lx)).ne h.symm)

variable {r : ℕ}
def order (h : ∑ i, a i = r) : Slot a ≃ Fin r :=
  Equiv.ofBijective (fun p => ⟨rank a p,(interval a p).2.trans_le ((upper a p.1).trans_eq h)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => injective a (congrArg Fin.val e), by
        unfold Slot
        simpa only [Fintype.card_sigma,Fintype.card_fin] using h⟩)

theorem rotated (x : Fin r) (k : ℕ) :
    ((finRotate r ^ k) x).val = (x.val + k) % r := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.add_def]
    simp only [ih,Fin.val_one',Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

end AtgCheck.Regular
