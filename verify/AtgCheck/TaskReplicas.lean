import AtgCheck.TaskReports

/-! Splitting the XOR shift between the interval port and the local
leaf preserves every replica. Gate tables may vary by replica. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset
open scoped Classical
variable {P X M T D : Type}
namespace Replicas
variable {g l : ℕ}

abbrev Whole (g l : ℕ) := Fin (2^g * 2^l)
abbrev Pair (g l : ℕ) := Lanes g × Lanes l

def move (d x : Whole g l) : Whole g l := ⟨x.val ^^^ d.val,by
  have t : 2^g * 2^l = (2:ℕ)^(g+l) := (pow_add ..).symm
  exact (Nat.xor_lt_two_pow (x.isLt.trans_eq t) (d.isLt.trans_eq t)).trans_eq t.symm⟩

def split (d : Whole g l) (x : Pair g l) : Pair g l :=
  (flip d.divNat x.1, flip d.modNat x.2)

lemma moves (d x : Whole g l) :
    finProdFinEquiv.symm (move d x) = split d (finProdFinEquiv.symm x) := by
  apply Prod.ext
  · exact Fin.ext Nat.xor_div_two_pow
  exact Fin.ext Nat.xor_mod_two_pow

lemma assemble (d : Whole g l) (x : Pair g l) :
    finProdFinEquiv (split d x) = move d (finProdFinEquiv x) := by
  apply finProdFinEquiv.symm.injective
  simp only [moves,Equiv.symm_apply_apply]

variable {W : Type} {J : P → Type}

def fieldMap (g l : ℕ) (W : Type) :
    (W → Whole g l → Bool) ≃ (W → Pair g l → Bool) :=
  Equiv.arrowCongr (Equiv.refl W) (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool))

variable [Fintype P] (table : (p : P) → Whole g l → (J p → Bool) → ℤ)
  (wire : ∀ p, J p → W) (shift : ∀ p, J p → Whole g l)

def full (b : W → Whole g l → Bool) :=
  ∏ p, ∏ z, table p z (fun i => b (wire p i) (move (shift p i) z))

def grouped (b : W → Pair g l → Bool) :=
  ∏ p, ∏ h, ∏ r, table p (finProdFinEquiv (h,r)) (fun i => b (wire p i) (split (shift p i) (h,r)))

theorem same_product (b : W → Whole g l → Bool) :
    grouped table wire shift (fieldMap g l W b) = full table wire shift b := by
  refine prod_congr rfl fun p _ => ?_
  let f (z : Whole g l) := table p z (fun i => b (wire p i) (move (shift p i) z))
  rw [← finProdFinEquiv.prod_comp f,Fintype.prod_prod_type]
  refine prod_congr rfl fun h _ => prod_congr rfl fun r _ => ?_
  unfold f
  apply congrArg (table p _)
  exact funext fun i => congrArg (b (wire p i)) (assemble _ _)

theorem same_sum [Fintype W] (measure : ℤ → ℤ)
    (ok : (W → Whole g l → Bool) → Prop) :
    (∑ b, if ok b then measure (full table wire shift b) else 0) =
    ∑ y, if ok ((fieldMap g l W).symm y) then measure (grouped table wire shift y) else 0 := by
  refine Fintype.sum_equiv (fieldMap g l W) _ _ fun x => ?_
  rw [same_product,Equiv.symm_apply_apply]

end Replicas
end AtgCheck.Tasks
