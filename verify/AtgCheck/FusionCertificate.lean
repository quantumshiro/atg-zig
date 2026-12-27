import AtgCheck.FusionLocal

/-! A placement certificate pulls a retained assignment and local
indices back to the full graph with its two independent demand ends.
A fixed selector may be removed if every omitted value contributes zero. -/
noncomputable section
namespace AtgCheck.Fusion
open Finset
open scoped Classical
variable {Y Z : Type}

structure Placement (f : Y → ℤ) (g : Z → ℤ) where
  assign : Z ↪ Y
  factor : ∀ q, f (assign q) = g q
  cover : ∀ y, f y ≠ 0 → ∃ q, assign q = y

namespace Placement

variable {f : Y → ℤ} {g : Z → ℤ}

def ofEquiv (e : Z ≃ Y) (h : ∀ q, f (e q) = g q) : Placement f g where
  assign := e.toEmbedding
  factor := h
  cover y _ := e.surjective y

theorem exact [Fintype Y] [Fintype Z] (p : Placement f g) : ∑ y, f y = ∑ z, g z := by
  have u : ∑ y ∈ univ.image p.assign, f y = ∑ y, f y :=
    sum_subset (subset_univ _) fun y _ hy => by
      by_contra h
      obtain ⟨q,rfl⟩ := p.cover y h
      exact hy (mem_image_of_mem _ (mem_univ q))
  rw [← u,sum_image p.assign.injective.injOn]
  exact sum_congr rfl (fun q _ => p.factor q)

end Placement

variable {I V : Type} [Fintype I] [Fintype V] (c : I → Cell)
variable (old : End c → End c → ℤ)
variable {X : Choice c → Type} [∀ h, Fintype (X h)]
  (p : (h : Choice c) → V → Position (X h))

theorem family
    (wiring : ∀ h, Placement (value c old h) (opened (p h))) (base : ℤ) :
    (2:ℚ)^base * (∑ a, old a a : ℤ) =
      ∑ h, ∑ l : Levels (p h), (2:ℚ)^(base + shift c h + weight (p h) l) * output (p h) l := by
  rw [replacement,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [(wiring h).exact,levels,Int.cast_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,zpow_add₀ (by norm_num : (2:ℚ)≠0),
    zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_natCast]
  ring

end AtgCheck.Fusion
