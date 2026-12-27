import AtgCheck.TagRoutePositions

/-! An explicit terminal width bound of 2k works on every unit frame, independently of the ambient dimension and precision. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Space
open StageDescent TensorRate TensorRate.Copy
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open scoped Pointwise

def terminals (φ : Euc.Space k →ₗᵢ[ℝ] F) :=
  insert (0:F) (univ.image (fun i : Axis k => φ (dir i)))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

lemma anchors (S : Finset I) (f : I → F) :
    W (insert (0:F) (S.image f)) ≤ ∑ i ∈ S, ‖f i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ne ih =>
    let L := insert (0:F) (S.image f)
    let R := ({f i,0} : Finset F)
    have left : (0:F) ∈ L := mem_insert_self ..
    have a : insert (0:F) ((insert i S).image f) ⊆ R + L := by
      rw [image_insert,insert_comm]
      intro x h
      rcases mem_insert.mp h with rfl|h
      · exact mem_add.mpr ⟨_,mem_insert_self ..,_,left,add_zero _⟩
      exact mem_add.mpr ⟨0,by simp [R],x,h,zero_add _⟩
    refine (W_mono a).trans ?_
    rw [W_add (insert_nonempty ..) ⟨0,left⟩,W_pair,dist_zero_right,sum_insert ne]
    exact add_le_add le_rfl ih

lemma uniform (φ : Euc.Space k →ₗᵢ[ℝ] F) : W (terminals φ) ≤ 2*(k:ℝ) := by
  simpa [terminals,Axis] using anchors univ (fun i : Axis k => φ (dir i))

end Space

end AtgCheck.TagRoute
