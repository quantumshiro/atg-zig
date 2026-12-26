import AtgCheck.S16Samples

/-! Quantitative finite-place transfer, parameterized only by the
monomial expansion and the interpolation coefficients. -/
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

variable [Fintype J] {N : Type} [Fintype N] {D p₀ : ℝ} {τ : Trace.Emb K}

abbrev Terms (s : Finset (FinPlace K)) (J N : Type) :=
  (↥s) × Trace.Emb K × J × N

def Recovery (N : Type) [Fintype N] (P : Bound I) (d h : ℕ) (M u D A : ℝ)
    (c : J × Entries I t → K) (σ : Trace.Emb K) :=
  ∃ (f : N → I → ℂ) (b : J → N → ℂ),
    (∀ j i, σ (c (j,i)) = ∑ n, b j n * ideal (f n) t i) ∧
    (∀ j n, ‖b j n‖ ≤ (2:ℝ)^A) ∧ (∀ n, fro (f n) ≤ (2:ℝ)^A) ∧
    ∀ n, ∃ Y, Certified P d h M Y u ∧ fro (f n - Y) ≤ (2:ℝ)^(-D)

omit [Fintype I] in
theorem expand (c : s → J × Entries I t → K) (u : s → J → K)
    (f : s → Trace.Emb K → N → I → ℂ) (b : s → Trace.Emb K → J → N → ℂ)
    (e : ∀ v σ j i, σ (c v (j,i)) = ∑ n, b v σ j n * ideal (f v σ n) t i) :
    corrections s (fun v => combine (c v) (u v)) = sum_powers t
      (fun z : Terms s J N => z.2.1 (u z.1 z.2.2.1) * b z.1 z.2.1 z.2.2.1 z.2.2.2)
      (fun z => f z.1 z.2.1 z.2.2.2) := by
  funext i
  simp only [sum_powers,corrections,Finset.sum_apply,Fintype.sum_prod_type,Function.comp_apply,
    combine,map_sum,map_mul,e,mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

variable [Nonempty J] [Nonempty N]

theorem finite {V : ∀ v : s, I → Local v.val} {c : s → J × Entries I t → K}
    (F : Framework P X w) (size : fro X ≤ (2:ℝ)^|bits I|)
    (data : Input s p p₀ H Q X x τ V) (budget : Budget I s p t q p₀ H Q)
    (cost : ∀ v, threshold K + q + Height.debt (c v) ≤ A)
    (basis : ∀ v : s, ∃ z : J → Local v.val,
      ∀ i, word t (V v) i = combine (atv v.val ∘ c v) z i)
    (hs : s.Nonempty) (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M) (hg : 0 ≤ g)
    (recover : ∀ v σ, Recovery N P d h M (w-g) D A (c v) σ) :
    Growth.Decomposable I t q (Fintype.card (Terms s J N)) d h (magnitude M (2*A)) g
      ((Arch.loss K q + error t (Fintype.card (Terms s J N)) A (2*A) D)^2) := by
  have ne : Nonempty (↥s) := nonempty_coe_sort.mpr hs
  obtain ⟨u,G,hu,grid,small⟩ := arithmetic F size data budget cost basis
  unfold Recovery at recover
  choose f b e hb hf cert using recover
  rw [expand c u f b e] at small
  apply samples F G _ _ ha hd hm hg grid small _ (fun z => hf z.1 z.2.1 z.2.2.2)
    (fun z => cert z.1 z.2.1 z.2.2.2)
  intro z
  rw [norm_mul,two_mul,Real.rpow_add (by norm_num)]
  exact mul_le_mul (hu _ _ _) (hb _ _ _ _) (norm_nonneg _) (by positivity)

end Prime
end AtgCheck.Transfer
