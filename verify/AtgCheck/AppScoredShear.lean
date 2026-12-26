import AtgCheck.AppScoredMinorBound

/-! The four-column example and the shear [[ 1,1],[0,1]]. The
maximum uses a single shared direction for all four weights. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

abbrev Four := Twice Bool

def shearMatrix (K : Type) [Field K] : Matrix Bool Bool K :=
  Matrix.of fun i j => if i = true ∧ j = false then 0 else 1

def parallelTag (i : Four) : ℕ :=
  if (ofLex i).2 then (if (ofLex i).1 then 2 else 1) else 0

lemma det_bool (A : Matrix Bool Bool K) :
    A.det = A false false * A true true - A false true * A true false := by
  let e : Fin 2 ≃ Bool :=
    ⟨![false,true],two 0 1,by intro i; fin_cases i <;> rfl,by intro i; cases i <;> rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e,Matrix.det_fin_two]
  rfl

theorem shear_basis (K : Type) [Field K] (e : Bool → Four) :
    LinearIndependent K (augment (shearMatrix K) ∘ e) ↔
      parallelTag (e false) ≠ parallelTag (e true) := by
  rw [← minor_ne,det_bool]
  simp only [minor,Matrix.of_apply]
  generalize e false = i
  generalize e true = j
  obtain ⟨⟨a,b⟩,rfl⟩ := toLex.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := toLex.surjective j
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [augment,shearMatrix,both,collect,parallelTag]

def topTwo (x y z : ℝ) := max (x+y) (max (x+z) (y+z))

abbrev v₁ : Four := toLex (false,false)
abbrev v₂ : Four := toLex (false,true)
abbrev v₃ : Four := toLex (true,false)
abbrev v₄ : Four := toLex (true,true)

def shearMax (w : Four → ℝ) := topTwo (max (w v₁) (w v₃)) (w v₂) (w v₄)

lemma pair_le_shearMax (w : Four → ℝ) {i j : Four} (h : parallelTag i ≠ parallelTag j) :
    w i + w j ≤ shearMax w := by
  have a : w v₁ + w v₂ ≤ shearMax w :=
    (add_le_add_left (le_max_left _ _) _).trans (le_max_left _ _)
  have b : w v₁ + w v₄ ≤ shearMax w :=
    (add_le_add_left (le_max_left _ _) _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have c : w v₃ + w v₂ ≤ shearMax w :=
    (add_le_add_left (le_max_right _ _) _).trans (le_max_left _ _)
  have d : w v₃ + w v₄ ≤ shearMax w :=
    (add_le_add_left (le_max_right _ _) _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have f : w v₂ + w v₄ ≤ shearMax w := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨⟨p,q⟩,rfl⟩ := toLex.surjective i
  obtain ⟨⟨r,s⟩,rfl⟩ := toLex.surjective j
  cases p <;> cases q <;> cases r <;> cases s <;>
    first | exact (h rfl).elim | assumption | rw [add_comm]; assumption

theorem shear_optimum (K : Type) [Field K] (w : Four → ℝ) :
    optimum (augment (shearMatrix K)) (augment_span _) w = shearMax w := by
  refine le_antisymm (optimum_le _ _ fun e h => ?_) ?_
  · rw [total,Fintype.sum_bool,add_comm]
    exact pair_le_shearMax w ((shear_basis K e).mp h)
  have m (i j : Four) (h : parallelTag i ≠ parallelTag j) :
      w i + w j ≤ optimum (augment (shearMatrix K)) (augment_span _) w := by
    have t := total_le (augment_span (shearMatrix K)) w ((shear_basis K (two i j)).mpr h)
    rwa [total,Fintype.sum_bool,two_right,two_left,add_comm] at t
  rw [shearMax,topTwo,← max_add_add_right,← max_add_add_right]
  exact max_le (max_le (m _ _ (by decide)) (m _ _ (by decide)))
    (max_le (max_le (m _ _ (by decide)) (m _ _ (by decide))) (m _ _ (by decide)))

end AtgCheck.Scored
