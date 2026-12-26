import AtgCheck.TileGrid
import AtgCheck.CheckPrice

/-! Translate centers and checks into the ambient Euclidean space.
The normalized points stay inside a ball that depends only on the tile. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable [NormedAddCommGroup E]
namespace GridBox
variable (b : Bundle E) (R : ℕ)

def site : Axis b → E
  | none => 0
  | some v => b.loc v.1 v.2

def atPoint (t : Centers b R) := ∑ j, (t j).val • site b j

def radius := ∑ j, ‖site b j‖
lemma radius_nonneg : 0 ≤ radius b := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma at_step (i : Axis b) (t : Centers b R) :
    atPoint b (R+1) (step b R i t) = atPoint b R t + site b i := by
  simp only [atPoint,step,add_smul,ite_smul,one_smul,zero_smul,Finset.sum_add_distrib]
  simp

lemma compatible : (tiling b R).fits (atPoint b R) (atPoint b (R+1)) := by
  intro j i t
  change atPoint _ _ (attach _ _ _ (.inl t)) = _
  rw [attached,at_step]
  rfl

variable [InnerProductSpace ℝ E]

lemma bounded (u : Checks b R) : ‖atPoint b (R+1) u‖ ≤ R * radius b := by
  refine (norm_sum_le ..).trans ?_
  rw [radius,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (u j).isLt))
    (norm_nonneg _)

lemma normalized (hr : 0 < R) (u : Checks b R) :
    ‖(R:ℝ)⁻¹ • atPoint b (R+1) u‖ ≤ radius b := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).mpr (bounded b R u)

end GridBox
end AtgCheck.Volume
