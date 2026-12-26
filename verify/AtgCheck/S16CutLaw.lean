import AtgCheck.S16Copies
import AtgCheck.BundleCut
import AtgCheck.S16Minors

/-! The cut-rank version of the price calculus. A spectral point on
two sites evaluates the ordinary matrix rank, so products are exact. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical
open Finset PerCopy
variable {S I J : Type} {t q b : ℕ} {E : ℝ}

namespace CutLaw
open AtgCheck.Cut
variable [Fintype I] (L : Layout S I) (f : S → Bool)

def bound : Bound I := fun v u => ((flatten (L.map f) v).rank:ℝ) ≤ (2:ℝ)^u

lemma at_point (φ : Point ℂ Bool) (v : I → ℂ) (u : ℝ) :
    bound L f v u ↔ φ (Obj.map f (tensorObj L v)) ≤ (2:ℝ)^u := by
  rw [bound,←flatten_rank φ]

lemma factor (t : ℕ) (v : Fin t → I → ℂ) :
    ((flatten ((L.pow t).map f) (tensor v)).rank:ℝ) = ∏ i, ((flatten (L.map f) (v i)).rank:ℝ) := by
  obtain ⟨φ,_⟩ := MenuPoint.exists_modular ℂ Bool
  have eq : (Raw.of (L.pow t) (tensor v)).obj = ∏ i, (Raw.of L (v i)).obj :=
    Raw.pi_obj (fun i => Raw.of L (v i))
  rw [←flatten_rank φ,eq,map_prod]
  change φ.toMonoid _ = _
  rw [map_prod]
  exact prod_congr rfl fun _ _ => flatten_rank _ _ _ _

theorem powers (t : ℕ) : Powers (bound L f) (bound (L.pow t) f) := by
  intro v w u price hu
  rw [bound,factor]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu)
  rw [Real.rpow_sum_of_pos (by norm_num)]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => price i)

open TensorClass in
lemma summed (φ : Point ℂ Bool) [Fintype J] (M : Layout Bool I) (v : J → I → ℂ) :
    φ (tensorObj M (∑ j, v j)) ≤ ∑ j, φ (tensorObj M (v j)) := by
  have le := (tensorClass_le_sum M (∑ j, v j)
    (fun j => tensorClass (tensorObj M (v j)))).mpr ⟨v,rfl,fun _ => le_rfl⟩
  have c := φ.monotone le
  rw [map_sum] at c
  simp only [Point.value_tensorClass] at c
  exact c

theorem laws : Laws (bound L f) where
  scale {v} _ c h := by
    obtain ⟨φ,_⟩ := MenuPoint.exists_modular ℂ Bool
    rw [at_point L f φ] at h ⊢
    apply le_trans _ h
    apply φ.res
    change (Raw.of (L.map f) _).obj.Res (Raw.of (L.map f) _).obj
    apply Obj.res_obj.mpr
    have q := Layout.res_mul v ((L.map f).pure_const c)
    rw [show (fun x => v x*c) = c • v from funext fun x => mul_comm _ _] at q
    exact q
  sum {J} _ _ {v} {u} h := by
    obtain ⟨φ,_⟩ := MenuPoint.exists_modular ℂ Bool
    rw [at_point L f φ]
    apply (summed φ (L.map f) v).trans
    apply le_trans (sum_le_sum (fun j _ => (at_point L f φ _ _).mp (h j)))
    rw [sum_const,card_univ,nsmul_eq_mul]
    have card : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos (α:=J)
    have bits := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) card
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show Real.logb 2 (Fintype.card J) + u ≤ u+3*Real.logb 2 (Fintype.card J) by linarith))
    rw [Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

end CutLaw
end AtgCheck.Transfer
