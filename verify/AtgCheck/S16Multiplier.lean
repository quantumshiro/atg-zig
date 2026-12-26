import AtgCheck.S16LocalRadius

/-! Multipliers from the all-place covering theorem. Only the selected
embeddings may be large, and the special place is centered at 1/e. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

namespace Multiplier
variable {x : I → K} {t q : ℕ} {U A H ρ : ℝ}


def focus (ι w : InfinitePlace K) : K := if w = ι then (ι.mult:K)⁻¹ else 0

def mass (s : Finset (InfinitePlace K)) := ∑ w ∈ s, (Place.inf w).weight

def radius (s : Finset (InfinitePlace K)) (U A : ℝ) (w : InfinitePlace K) :=
  if w ∈ s then U else -A

lemma arch_sum (s : Finset (InfinitePlace K)) (U : ℝ) (ha : 0 ≤ A) :
    mass s * U - A ≤ ∑ w, (Place.inf w).weight * radius s U A w := by
  have le (w : InfinitePlace K) : (if w ∈ s then (Place.inf w).weight * U else 0)
      - (Place.inf w).weight * A ≤ (Place.inf w).weight * radius s U A w := by
    rw [radius]
    split
    · exact sub_le_self _ (mul_nonneg (Place.weight_pos _).le ha)
    simp
  have b := sum_le_sum (s:=univ) (fun w _ => le w)
  rw [sum_sub_distrib,sum_ite,filter_mem_eq_inter,univ_inter,sum_const_zero,add_zero,
    ←sum_mul,←sum_mul,Place.sum_weight_inf,one_mul] at b
  exact b

lemma arch_local (v : K) {z : K} (σ : K →+* ℂ) (B : ℝ)
    (h : ‖algebraMap K (Infinity (InfinitePlace.mk σ)) z -
      algebraMap K (Infinity (InfinitePlace.mk σ)) v‖ ≤ (2:ℝ)^B) :
    ‖σ z - σ v‖ ≤ (2:ℝ)^B := by
  rw [←map_sub,Place.norm_algebraMap] at h
  rw [←map_sub]
  exact h

theorem arch (ι : InfinitePlace K) (s : Finset (InfinitePlace K)) (ha : 0 ≤ A)
    (h : threshold K ≤ mass s * U - A - q - t * Height.debt x) :
    ∃ ξ : K, (∀ σ : K →+* ℂ, ‖σ ξ - σ (focus ι (InfinitePlace.mk σ))‖ ≤
        (2:ℝ)^(radius s U A (InfinitePlace.mk σ))) ∧
      (∀ v : FinPlace K, v.abv ξ ≤ (2:ℝ)^Height.radius x t q v) := by
  let a (w : InfinitePlace K) := algebraMap K (Infinity w) (focus ι w)
  obtain ⟨ξ,p,r⟩ := covering (Height.support x) (radius s U A) (Height.radius x t q) a
    (fun _ => 0) (Height.realized x t q) (fun v hv => ⟨rfl,Height.standard x t q v hv⟩)
    (by rw [Height.charge x t q (Finset.Subset.refl _)]; linarith [arch_sum s U ha])
  refine ⟨ξ,fun σ => arch_local _ σ _ (p _),?_⟩
  intro v
  simpa [Local,Place.norm_algebraMap] using r v

/-- The cost of approximating scalars at finite places depends only
on the joint denominator of the coefficient tensors and their desired
congruence. The targets themselves are unconstrained in the completions. -/
theorem lift (s : Finset (FinPlace K)) (y : ∀ v : FinPlace K, Local v)
    (hy : ∀ v ∉ s, y v = 0) (h : threshold K + q + Height.debt x ≤ H) :
    ∃ u : K, (∀ σ : K →+* ℂ, ‖σ u‖ ≤ (2:ℝ)^H) ∧
      ∀ v : FinPlace K, ‖algebraMap K (Local v) u - y v‖ ≤ (2:ℝ)^Height.radius x 1 q v := by
  obtain ⟨u,p,r⟩ := covering (Height.support x ∪ s) (fun _ => H) (Height.radius x 1 q)
    (fun _ => 0) y (Height.realized x 1 q)
    (fun v hv => by
      rw [mem_union,not_or] at hv
      exact ⟨hy _ hv.2,Height.standard x 1 q _ hv.1⟩)
    (by rw [Height.charge x 1 q subset_union_left,←sum_mul,Place.sum_weight_inf]
        push_cast
        linarith)
  refine ⟨u,?_,r⟩
  intro σ
  have e := p (InfinitePlace.mk σ)
  rw [sub_zero,Place.norm_algebraMap] at e
  exact e

end Multiplier
end AtgCheck.Transfer
