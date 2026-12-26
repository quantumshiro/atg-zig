import AtgCheck.FluxEnds

/-! Fixed terminals for the two endpoints, midpoint and decoding. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}

structure Plot (S U E : Type) where
  x : S → E
  pole : U → E
  H : ℝ
  pos : 0 ≤ H

namespace Plot
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype S] [Fintype U]
    (p : Plot S U E)

def base := Finset.univ.image p.x
def V := Finset.univ.image p.pole
def remote (u : U) := (2 * p.H) • p.pole u
def outer (u : U) := (p.H + 1) • p.pole u
def z (j : U × S) := p.x j.2 + p.H • p.pole j.1
def cloud (s : S) := p.V.image (fun v => p.x s + p.H • v)
def terminals := Finset.univ.image p.remote ∪ p.base.image ((2:ℝ) • ·) ∪
    Finset.univ.image p.z ∪ Finset.univ.image p.outer

lemma outer_mem (u : U) : p.outer u ∈ p.terminals := by
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

lemma remote_sub : Finset.univ.image p.remote ⊆ p.terminals :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

lemma double_mem {x : E} (hx : x ∈ p.base) : (2:ℝ) • x ∈ p.terminals :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))

lemma z_mem (j : U × S) : p.z j ∈ p.terminals :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

omit [Fintype S] in
lemma cloud_eq (s : S) :
    p.cloud s = Finset.univ.image (fun u => p.z (u,s)) := by
  rw [cloud,V,Finset.image_image]
  rfl

omit [Fintype S] in
lemma cloud_nonempty [Nonempty U] (s : S) : (p.cloud s).Nonempty := by
  rw [cloud_eq]
  exact Finset.univ_nonempty.image _

lemma cloud_sub (s : S) : p.cloud s ⊆ p.terminals := by
  rw [cloud_eq]
  exact Finset.image_subset_iff.mpr fun u _ => p.z_mem _

omit [Fintype S] [Fintype U] in
lemma midpoint (j : U × S) :
    (1-1/2:ℝ) • p.remote j.1 + (1/2:ℝ) • ((2:ℝ) • p.x j.2) = p.z j := by
  rw [remote,z,smul_smul,smul_smul,show (1-1/2:ℝ)*(2*p.H) = p.H by ring,
    show (1/2:ℝ)*2 = 1 by norm_num,one_smul,add_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gain (j : U × S) := W (insert (p.outer j.1) (p.cloud j.2)) - W (p.cloud j.2)

omit [BorelSpace E] [Fintype S] in
lemma remote_width : W (Finset.univ.image p.remote) = (2*p.H)*W p.V := by
  rw [← W_image_smul _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.pos),V,Finset.image_image]
  rfl

omit [BorelSpace E] [Fintype S] in
lemma outer_width : W (Finset.univ.image p.outer) = (p.H+1)*W p.V := by
  rw [← W_image_smul _ (add_nonneg p.pos (by norm_num : (0:ℝ) ≤ 1)),V,Finset.image_image]
  rfl

omit [Fintype S] in
lemma gain_nonneg (j : U × S) : 0 ≤ p.gain j :=
  sub_nonneg.mpr (W_mono (Finset.subset_insert ..))

variable [Field K] [Fintype I] [∀ i, Fintype (D i)]
    (o : I → S) (u₀ : U) {b : Word D → K}

lemma endpoint_a (b : Word D → K) [Nonempty (Codes b)] :
    Cost W p.terminals (tensorObj (atPoles o D p.remote) (duplicate o u₀ b))
      (2*p.H*W p.V*bits (Codes b)) := by
  intro π hp
  refine Fits.res ?_ (exact_supply o p.remote u₀ b)
  intro _
  rw [Price.label, width_value π (s := Finset.univ.image p.remote) (by simp),← p.remote_width]
  exact mul_le_mul_of_nonneg_right (Test.fee hp p.remote_sub) (bits_nonneg _)

lemma endpoint_b {M : ℝ} (h : Uniform p.base (tensorObj (legs D (p.x ∘ o)) b) M) :
    Cost W p.terminals
      (tensorObj (atSites (U := U) o D (fun s => (2:ℝ) • p.x s)) (duplicate o u₀ b)) (2*M) := by
  intro π hp
  refine Fits.res ?_ (unpriced_copy o _ u₀ b)
  let f := fun x : E => (2:ℝ) • x
  have bound := h.lipschitz (p := π.pull f) (r := 2) (by norm_num) (by
    intro x hx y hy
    rw [Price.d_pull]
    apply (Test.short hp _ (p.double_mem hx) _ (p.double_mem hy)).trans
    rw [dist_smul₀,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
  rw [fits_pull,← tensorObj_map,legs_map] at bound
  exact bound

end Plot
end AtgCheck.Flux
