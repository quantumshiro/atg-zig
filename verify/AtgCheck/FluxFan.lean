import AtgCheck.Poles
import OAI.NumberTheory.Transcendence.TensorRate.GaussianLimit

/-! Choose a finite set of unit vectors. The cells of its normal fan
have radius at most η, and the scaled hull dominates all terminals. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Fan (U E : Type) [NormedAddCommGroup E] (B η : ℝ) where
  ray : U → E
  injective : Function.Injective ray
  unit : ∀ u, ‖ray u‖ = 1
  cover : ∀ g : E, ‖g‖ = 1 → ∃ u, ‖g-ray u‖ ≤ η
  radius : 0 ≤ B
  scale : η ≤ 1

theorem net [FiniteDimensional ℝ E] [Nontrivial E] {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (small : η ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U), Nonempty (Fan U E B η) := by
  obtain ⟨t,sub,fin,cov⟩ := (isCompact_sphere (0:E) 1).finite_cover_balls hη
  have pick (g : E) (hg : ‖g‖ = 1) : ∃ u : t, ‖g-u.val‖ ≤ η := by
    have hit := cov (show g ∈ Metric.sphere (0:E) 1 from by simpa [Metric.mem_sphere] using hg)
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hit
    obtain ⟨mem,near⟩ := Set.mem_iUnion.mp hu
    exact ⟨⟨u,mem⟩,by simpa [dist_eq_norm] using (Metric.mem_ball.mp near).le⟩
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := (0:E)) |>.mpr (zero_le_one' ℝ)
  obtain ⟨u,_⟩ := pick x (by simpa [Metric.mem_sphere] using hx)
  exact ⟨t,fin.fintype,⟨u⟩,⟨⟨Subtype.val,Subtype.val_injective,fun w =>
    by simpa [Metric.mem_sphere] using sub w.prop,pick,hB,small⟩⟩⟩

namespace Fan
variable [Fintype U] [Nonempty U] {B η : ℝ} (a : Fan U E B η)

def pole (u : U) := (2*(B+1)) • a.ray u
def poles := Finset.univ.image a.pole

omit [Nonempty U] in
lemma mem (u : U) : a.pole u ∈ a.poles := Finset.mem_image_of_mem _ (Finset.mem_univ _)
lemma ne : a.poles.Nonempty := Finset.univ_nonempty.image _

def pick (g : E) : U :=
  (Finset.exists_max_image Finset.univ (fun u => ⟪g,a.pole u⟫) Finset.univ_nonempty).choose

lemma optimal (g : E) (u : U) : ⟪g,a.pole u⟫ ≤ ⟪g,a.pole (a.pick g)⟫ :=
  (Finset.exists_max_image Finset.univ (fun u => ⟪g,a.pole u⟫)
    Finset.univ_nonempty).choose_spec.2 u (Finset.mem_univ _)

lemma peak (g : E) : support a.poles a.ne g = ⟪g,a.pole (a.pick g)⟫ := by
  apply le_antisymm _ (Finset.le_sup' (fun x => ⟪g,x⟫) (a.mem _))
  apply Finset.sup'_le
  intro x hx
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  exact a.optimal g u

omit [Fintype U] [Nonempty U] [InnerProductSpace ℝ E] in
include a in
lemma positive : 0 < 2*(B+1) := by have := a.radius; positivity

lemma close {g : E} (hg : ‖g‖ = 1) : ‖g - a.ray (a.pick g)‖ ≤ η := by
  obtain ⟨u,hu⟩ := a.cover g hg
  apply le_trans _ hu
  have high := a.optimal g u
  simp only [pole,real_inner_smul_right] at high
  have h := le_of_mul_le_mul_left high a.positive
  have d : ‖g-a.ray (a.pick g)‖ ^ 2 ≤ ‖g-a.ray u‖ ^ 2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,a.unit,a.unit]
    linarith
  exact le_of_sq_le_sq d (norm_nonneg _)

lemma dominates {g x : E} (hg : ‖g‖ = 1) (hx : ‖x‖ ≤ B) :
    ⟪g,x⟫ ≤ support a.poles a.ne g := by
  have half := (a.close hg).trans a.scale
  have h : ‖g-a.ray (a.pick g)‖ ^ 2 ≤ 1^2 :=
    pow_le_pow_left₀ (norm_nonneg _) half _
  rw [norm_sub_sq_real,hg,a.unit] at h
  have low : 1/2 ≤ ⟪g,a.ray (a.pick g)⟫ := by linarith
  have high := (le_abs_self _).trans (abs_real_inner_le_norm g x)
  rw [hg,one_mul] at high
  rw [a.peak,pole,real_inner_smul_right]
  linarith only [high,hx,mul_le_mul_of_nonneg_left low a.positive.le]

end Fan
end AtgCheck.Flux
