import AtgCheck.IslandRamWiring

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Canonical packing for an arbitrary number of active bits. There
is no bound by the word width or the host's native integer size. -/
namespace Contiguous
variable {b k : ℕ}
def count (b k : ℕ) := if k = 0 then 0 else (k-1)/b + 1

lemma small (b k : ℕ) : count b k ≤ k := by
  unfold count
  split
  · omega
  have := Nat.div_le_self (k-1) b
  omega

lemma room (hb : 0 < b) (k : ℕ) : k ≤ count b k * b := by
  by_cases z : k=0
  · omega
  have h : (k-1)/b < count b k := by rw [count,if_neg z];omega
  have := (Nat.div_lt_iff_lt_mul hb).mp h
  omega

def field (hb : 0 < b) (i : Fin k) : Fin (count b k) × Fin b :=
  finProdFinEquiv.symm (i.castLE (room hb k))

def pad (b k : ℕ) (x : Fin (count b k)) (y : Fin b) :=
  decide (k ≤ (finProdFinEquiv (x,y)).val)

theorem live (hb : 0 < b) (x : Fin k) : pad b k (field hb x).1 (field hb x).2 = false := by
  rw [pad,Prod.mk.eta,field,Equiv.apply_symm_apply,Fin.val_castLE]
  exact decide_eq_false (Nat.not_le.mpr x.isLt)

def plan (hb : 0 < b) (k : ℕ) : Packing b (count b k) k where
  pad := pad b k
  place := {
    toFun := fun i => ⟨field hb i,live hb i⟩
    invFun := fun p => ⟨(finProdFinEquiv p.1).val,by
      have h := p.2
      simpa [pad] using h⟩
    left_inv := by
      intro i
      apply Fin.ext
      change (finProdFinEquiv (field hb i)).val = _
      rw [field,Equiv.apply_symm_apply,Fin.val_castLE]
    right_inv := by
      intro i
      apply Subtype.ext
      apply finProdFinEquiv.injective
      apply Fin.ext
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
  }

theorem position (hb : 0 < b) (x : Fin k) :
    ((plan hb k).place x).1.1.val = x.val / b ∧
      ((plan hb k).place x).1.2.val = x.val % b := by
  change (field hb x).1.val = _ ∧ (field hb x).2.val = _
  rw [field,finProdFinEquiv_symm_apply]
  exact ⟨rfl,rfl⟩

end Contiguous
end AtgCheck.IslandRam
