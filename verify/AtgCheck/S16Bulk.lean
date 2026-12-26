import AtgCheck.S16Certified

/-! Coordinate-to-Frobenius estimates and the common bound on
the first truncation, uniform over every complex embedding. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Arch

theorem coordinates (h : ∀ i, ‖X i‖ ≤ (2:ℝ)^H) : fro X ≤ (2:ℝ)^(bits I + H) := by
  have p : (Fintype.card I:ℝ) ≤ (2:ℝ)^bits I := by
    rw [bits,Nat.card_eq_fintype_card]
    rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)).eq_or_lt with e|e
    · rw [←e];positivity
    rw [Real.rpow_logb (by norm_num) (by norm_num) e]
  rw [Real.rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p (by positivity))
  rw [square_eq,Real.sqrt_le_iff,mul_pow]
  refine ⟨by positivity,?_⟩
  unfold square
  apply (sum_le_sum (s:=univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _

def Bulk (x : I → K) (H : ℝ) := ∀ σ : Trace.Emb K, fro (σ ∘ x) ≤ (2:ℝ)^(2*H-2)

omit [NumberField K] [Fintype I] in
theorem bulk_integer (h : ∀ σ : Trace.Emb K, σ ∘ x = X) (hx : fro X ≤ (2:ℝ)^H)
    (hh : 2 ≤ H) : Bulk x H := by
  intro σ
  rw [h]
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem bulk_height (h : Height.size x ≤ H) (hw : bits I + 2 ≤ H) : Bulk x H :=
  fun σ => (coordinates (X:=σ ∘ x) (Height.arch h σ)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

lemma double_bound (hx : fro X ≤ (2:ℝ)^H) (hy : fro Y ≤ (2:ℝ)^H) :
    fro (X-Y) ≤ (2:ℝ)^(H+1) := by
  apply (fro_sub X Y).trans
  rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_two]
  exact add_le_add hx hy

lemma one_double (hx : fro X ≤ (2:ℝ)^H) (hy : fro (X-Y) ≤ (2:ℝ)^(-Q)) (hq : 0 ≤ Q)
    (hh : 0 ≤ H) : fro Y ≤ (2:ℝ)^(H+1) := by
  have p := hy.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -Q ≤ H))
  simpa only [sub_sub_cancel] using double_bound hx p

omit [NumberField K] in
lemma diff (hx : Bulk x H) (hy : Bulk y H) (σ : Trace.Emb K) :
    fro (σ ∘ y - σ ∘ x) ≤ (2:ℝ)^(2*H-1) := by
  rw [show 2*H-1 = 2*H-2+1 by ring]
  exact double_bound (hy σ) (hx σ)

omit [NumberField K] in
theorem global (hx : Bulk x H) (hy : Bulk y H) (σ : Trace.Emb K) :
    fro (σ ∘ Power.corrected t k x y) ≤ (2:ℝ)^(2*t*H) := by
  rw [show σ ∘ Power.corrected t k x y = Power.corrected t k (σ ∘ x) (σ ∘ y) from
    funext (Power.map σ t k x y)]
  have h := (hx σ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith : 2*H-2 ≤ 2*H-1))
  apply (Power.global t k h (diff hx hy σ)).trans_eq
  rw [←Real.rpow_mul_natCast (by norm_num),←Real.rpow_natCast,←Real.rpow_add (by norm_num)]
  congr 1
  ring

end Arch
end AtgCheck.Transfer
