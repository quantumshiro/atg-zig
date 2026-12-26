import AtgCheck.CircuitPolynomial

/-! Factor every correction in its actual presentation. The first
factor is an isometry *onto* the image, including for rank zero.
The second factor preserves the norm of each output of the original
matrix, so the certificate uses no enlarged norm hypothesis. -/
noncomputable section
namespace AtgCheck.Circuit
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Finset
open scoped Classical Matrix
variable {I O M V A J X R : Type}
open scoped Real
variable {H : ℝ} {N : Type}

abbrev Lin [Fintype N] (T : Matrix M N ℂ) := (Matrix.toLpLin 2 2) T
def Bounded [Fintype M] [Fintype N] (T : Matrix M N ℂ) (H : ℝ) : Prop :=
  ∀ y, ‖Lin T y‖ ≤ H * ‖y‖

variable [Fintype M] [Fintype N]

lemma Bounded.entry {T : Matrix M N ℂ} (h : Bounded T H) (i : M) (j : N) :
    ‖T i j‖ ≤ H := by
  have le := (PiLp.norm_apply_le (Lin T (PiLp.single 2 j (1:ℂ))) i).trans
    (h (PiLp.single 2 j (1:ℂ)))
  simpa only [Lin,Matrix.toLpLin_apply,PiLp.ofLp_single,
    Matrix.mulVec_single_one,WithLp.ofLp_toLp,Matrix.col_apply,PiLp.norm_single,
    norm_one,mul_one] using le

structure ImageFactors (T : Matrix M N ℂ) where
  left : Matrix M (Fin T.rank) ℂ
  right : Matrix (Fin T.rank) N ℂ
  product : left * right = T
  isometry : ∀ x, ‖Lin left x‖ = ‖x‖
  image : (Lin left).range = (Lin T).range
  preserve : ∀ y, ‖Lin right y‖ = ‖Lin T y‖

theorem factors_exist (T : Matrix M N ℂ) : Nonempty (ImageFactors T) := by
  let f := Lin T
  let E := f.range
  have h : Module.finrank ℂ E = T.rank := by
    unfold E f Lin
    rw [Matrix.toLpLin_eq_toLin]
    exact (Matrix.rank_eq_finrank_range_toLin ..).symm
  let b := (stdOrthonormalBasis ℂ E).reindex (finCongr h)
  let U := E.subtype.comp b.repr.symm.toLinearEquiv.toLinearMap
  let V := b.repr.toLinearEquiv.toLinearMap.comp f.rangeRestrict
  let L := (Matrix.toLpLin 2 2).symm U
  let R := (Matrix.toLpLin 2 2).symm V
  have left : Lin L = U := (Matrix.toLpLin 2 2).apply_symm_apply _
  have right : Lin R = V := (Matrix.toLpLin 2 2).apply_symm_apply _
  refine ⟨L,R,?_,?_,?_,?_⟩
  · apply (Matrix.toLpLin 2 2).injective
    have comp : Lin (L * R) = (Lin L).comp (Lin R) := by
      apply LinearMap.ext
      intro y
      simp only [Lin,Matrix.toLpLin_apply,LinearMap.comp_apply,
        Matrix.mulVec_mulVec]
    change Lin (L * R) = f
    rw [comp,left,right]
    apply LinearMap.ext
    intro y
    change (b.repr.symm (b.repr (f.rangeRestrict y)) : E).val = f y
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · intro x
    rw [left]
    exact b.repr.symm.norm_map x
  · rw [left]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (b.repr.symm x).property
    intro x hx
    refine ⟨b.repr (⟨x,hx⟩ : E),?_⟩
    change (b.repr.symm (b.repr (⟨x,hx⟩ : E)) : E).val = x
    rw [LinearIsometryEquiv.symm_apply_apply]
  intro y
  rw [right]
  exact b.repr.norm_map (f.rangeRestrict y)

def factors (T : Matrix M N ℂ) : ImageFactors T := (factors_exist T).some

theorem ImageFactors.bounds {T : Matrix M N ℂ} (F : ImageFactors T)
    (h : Bounded T H) (large : 1 ≤ H) : Bounded F.left H ∧ Bounded F.right H := by
  constructor
  · intro x
    rw [F.isometry]
    exact le_mul_of_one_le_left (norm_nonneg _) large
  intro y
  rw [F.preserve]
  exact h y

end AtgCheck.Circuit
