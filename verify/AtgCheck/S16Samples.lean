import AtgCheck.S16Arithmetic

/-! Replace powered specializations by powered, certified approximations.
The scalar charge and the number of terms are both explicit. -/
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

namespace Prime
variable {R J : Type} [NormedField R] [IsUltrametricDist R]
variable {p : ℕ} {v : FinPlace K} {s : Finset (FinPlace K)}

variable [Fintype J] {B D : ℝ}

def magnitude (M B : ℝ) := M+(2:ℝ)^B

def error (t m : ℕ) (A B D : ℝ) := m*(2:ℝ)^(B+t+(A+1)*t-D)

def sum_powers (t : ℕ) (c : J → ℂ) (x : J → I → ℂ) :=
  ∑ j, c j • ideal (x j) t

omit [Fintype I] in
theorem powers (t : ℕ) (a : J → Factor P d h M) (c : J → ℂ) (hg : 0 ≤ g)
    (price : ∀ j, (a j).price ≤ w-g) (bound : ∀ j, ‖c j‖ ≤ M) :
    ∃ p : Products J P t d h M (t*(w-g/2)), p.value = sum_powers t c (fun j => (a j).value) := by
  have cost (j : J) : (∑ _ : Fin t, (a j).price) ≤ t*(w-g/2) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [price j]) (by positivity)
  refine ⟨⟨fun j _ => a j,c,bound,cost⟩,?_⟩
  funext i
  simp [Products.value,sum_powers,Finset.sum_apply,ideal,tensor]

theorem approximation (t : ℕ) (c : J → ℂ) (f v : J → I → ℂ) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hc : ∀ j, ‖c j‖ ≤ (2:ℝ)^B) (hf : ∀ j, fro (f j) ≤ (2:ℝ)^A)
    (close : ∀ j, fro (f j - v j) ≤ (2:ℝ)^(-D)) :
    fro (sum_powers t c f - sum_powers t c v) ≤ error t (Fintype.card J) A B D := by
  have e (j : J) : fro (c j • ideal (f j) t - c j • ideal (v j) t) ≤
      (2:ℝ)^(B+t+(A+1)*t-D) := by
    rw [←smul_sub]
    apply (Trace.times (hc j) (Arch.plain t (hf j) (close j) ha hd)).trans_eq
    rw [←Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [sum_powers,sum_powers,←sum_sub_distrib]
  apply (fro_sum ..).trans
  apply (sum_le_sum (fun j _ => e j)).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl

variable [Nonempty J]

theorem samples (F : Framework P X w) (G : Entries I t → ℂ) (c : J → ℂ) (f : J → I → ℂ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M) (hg : 0 ≤ g)
    (grid : ∀ i, DivBy (G i) q) (small : fro (ideal X t - (G + sum_powers t c f)) ≤ δ)
    (hc : ∀ j, ‖c j‖ ≤ (2:ℝ)^B) (hf : ∀ j, fro (f j) ≤ (2:ℝ)^A)
    (cert : ∀ j, ∃ Y, Certified P d h M Y (w-g) ∧ fro (f j - Y) ≤ (2:ℝ)^(-D)) :
    Growth.Decomposable I t q (Fintype.card J) d h (magnitude M B) g
      ((δ + error t (Fintype.card J) A B D)^2) := by
  choose y hy close using cert
  choose a eq price using fun j => (hy j).increase (show M ≤ magnitude M B from
    le_add_of_nonneg_right (by positivity))
  obtain ⟨p,ep⟩ := powers t a c hg price (fun j => (hc j).trans (le_add_of_nonneg_left hm))
  apply assemble F p G grid (Y:=X) (fun i => by simpa using DivBy.zero (q:ℤ))
  simp_rw [ep,eq]
  have total := (Trace.plus ..).trans
    (add_le_add small (approximation t c f y ha hd hc hf close))
  rw [show ideal X t - (G + sum_powers t c y) =
    (ideal X t - (G + sum_powers t c f)) + (sum_powers t c f - sum_powers t c y) by abel]
  exact total

end Prime
end AtgCheck.Transfer
