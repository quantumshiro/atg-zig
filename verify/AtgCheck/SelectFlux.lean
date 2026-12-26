import AtgCheck.FanFee
import AtgCheck.FluxScores

/-! Independent of the locations and number of walls, ask each pole to
select a determining set of maximum score in its own direction. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma score_parts [Fintype I] [Fintype S]
    (D : I → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (o : I → S) (x : S → E) (P : U → Finset I) (u : U) (g : E) :
    score D (x ∘ o) (P u) g = ∑ s, bits (Part o P D (u,s)) * ⟪x s,g⟫ := by
  rw [score,← Finset.sum_fiberwise _ o]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Part,bits_pi,Finset.sum_mul,← Finset.sum_subtype
    ((P u).filter (fun i => o i = s))
    (p := fun i => o i = s ∧ i ∈ P u) (by simp [and_comm])
    (fun i => bits (D i) * ⟪x s,g⟫)]
  exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]

namespace Fan
variable [Fintype U] [Nonempty U] {B η : ℝ} (a : Fan U E B η)

lemma choose [Fintype I] [Zero K] (b : Word D → K)
    (x : I → E) {L : ℝ} (hl : ∑ i, bits (D i) ≤ L) (hx : ∀ i, ‖x i‖ ≤ B)
    (Y : Set E) (hy : Y.Nonempty) (inc : E → Finset I)
    (dec : ∀ g ∈ Y, Function.Bijective
      (fun j : Function.support b => fun i : inc g => j.1 i)) :
    ∃ P : U → Finset I, Decodes P b ∧
      ∀ g ∈ Y, ‖g‖ = 1 →
        score D x (inc g) g ≤ score D x (P (a.pick g)) g + 2 * (L * (B * η)) := by
  let A : Finset (Finset I) := Finset.univ.filter (· ∈ inc '' Y)
  obtain ⟨v,hv⟩ := hy
  have ne : A.Nonempty := ⟨inc v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,rfl⟩⟩
  choose P valid best using fun u => Finset.exists_max_image A (fun J => score D x J (a.ray u)) ne
  refine ⟨P,fun u => ?_,?_⟩
  · obtain ⟨g,hg,eq⟩ := (Finset.mem_filter.mp (valid u)).2
    change Function.Bijective (fun j : Function.support b => fun i : P u => j.1 i)
    rw [← eq]
    exact dec g hg
  intro g hg unit
  have small := a.close unit
  have left := vary D x hl hx a.radius (inc g) small
  have right := vary D x hl hx a.radius (P (a.pick g))
    (show ‖a.ray (a.pick g) - g‖ ≤ η by rw [norm_sub_rev]; exact small)
  have mid := best (a.pick g) (inc g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,rfl⟩)
  linarith only [left,mid,right]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem compare (ang : Angular E μ) [Fintype S] (x : S → E) (hx : ∀ s, ‖x s‖ ≤ B)
    [Fintype I] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [Zero K] (o : I → S) (b : Word D → K)
    {L : ℝ} (hl : ∑ i, bits (D i) ≤ L)
    (walls : Finset E) (nw : 0 ∉ walls) (hy : (directions E walls).Nonempty)
    (inc : E → Finset I)
    (loc : ∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g)
    (dec : ∀ g ∈ directions E walls, Function.Bijective
      (fun j : Function.support b => fun i : inc g => j.1 i)) :
    ∃ P : U → Finset I, Decodes P b ∧
      (∫ g, score D (x ∘ o) (inc g) g ∂μ) ≤
      bits (Codes b)*W a.poles - (∑ j, bits (Part o P D j)*a.fee μ x j)
        + μ.real Set.univ * (2*(L*(B*η))) := by
  have ht (i) : ‖(x ∘ o) i‖ ≤ B := hx _
  obtain ⟨P,hP,best⟩ := a.choose b (x ∘ o) hl ht _ hy inc dec
  have int := integrable_score ang nw D (x ∘ o) hl ht a.radius inc loc
  have eq := a.integral ang x hx (fun j => bits (Part o P D j)) (bits (Codes b))
    (fun u => by rw [parts_bits,code_bits P hP u])
  have := ang.finite
  refine ⟨P,hP,?_⟩
  have est := integral_mono_ae int (eq.1.add (integrable_const (2*(L*(B*η))))) (by
    filter_upwards [typical ang nw] with g hg
    simpa only [Pi.add_apply,score_parts] using best g hg hg.1)
  simp only [Pi.add_apply] at est
  rw [integral_add eq.1 (integrable_const (2*(L*(B*η)))),integral_const,smul_eq_mul,eq.2] at est
  exact est

end Fan
end AtgCheck.Flux
