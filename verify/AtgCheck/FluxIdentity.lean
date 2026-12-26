import AtgCheck.FluxDecoder

/-! Decode the exact tensor. Nonzero contributions have a unique
replicated word, and the input sign cancels a local output sign. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
variable [Fintype S] [Fintype U] [Nonempty U] [Fintype I] [∀ i, Fintype (D i)]
    [RCLike K]

namespace Decoder
variable {p : Plot S U E} {o : I → S} {P : U → Finset I}
    {b : Word D → K} [Nonempty (Codes b)] {cap err : ℝ}
    (d : Decoder p o P b cap err)

def weight (u₀ : U) (v : d.out.Index) (w : Rep U o D) : ℤ :=
  if d.pass (v,w) then (if b (d.code v u₀).val = 1 then 1 else -1) else 0

def run (u₀ : U) (F : Rep U o D × d.r.Index → K) (v : d.out.Index) : K :=
  ∑ w, (d.weight u₀ v w : K) * F (w,d.idle v)

lemma detect (hp : Decodes P b) (v : d.out.Index) (x : Codes b) :
    d.pass (v,spread o U x.val) ↔
      (∀ u, d.code v u = x) ∧ (∀ j, (d.tags j).Agree (d.tag v j)) := by
  have equivalence (j) : d.check j (v,spread o U x.val) = true ↔
      part o P j (d.code v j.1).val = part o P j x.val ∧ (d.tags j).Agree (d.tag v j) :=
    (d.guard j).spec.good (part o P j x.val) _ _
  refine ⟨fun h => ⟨fun u => identify o P hp u (fun s => ((equivalence _).mp (h (u,s))).1),
    fun j => ((equivalence j).mp (h j)).2⟩,?_⟩
  rintro ⟨h,t⟩ j
  exact (equivalence j).mpr ⟨by rw [h],t j⟩

lemma agree (hp : Decodes P b) (u₀ : U) (v : d.out.Index) :
    d.out.Agree v ↔ d.pass (v,spread o U (d.code v u₀).val) ∧ d.r.Agree (d.idle v) := by
  rw [d.detect hp]
  refine ⟨fun h => ⟨⟨fun u => h (.inl ()) u u₀,fun j k => h (.inr (.inr ⟨j,k⟩))⟩,
    fun k => h (.inr (.inl k))⟩,?_⟩
  rintro ⟨⟨e,t⟩,k⟩ (u|i)
  · cases u
    exact fun a a' => (e a).trans (e a').symm
  cases i with
  | inl j => exact k j
  | inr j => exact t j.1 j.2

lemma weight_cast (hb : ∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1)
    (u₀ : U) (v : d.out.Index) (w : Rep U o D) :
    (d.weight u₀ v w : K) = if d.pass (v,w) then b (d.code v u₀).val else 0 := by
  have h := (hb (d.code v u₀).val).resolve_left (d.code v u₀).prop
  rcases h with h|h <;> norm_num [weight,h]

lemma unique_word (hp : Decodes P b) (u₀ : U) (v : d.out.Index) (w : Rep U o D)
    (ok : d.pass (v,w)) (live : duplicate o u₀ b w ≠ 0) :
    w = spread o U (d.code v u₀).val := by
  unfold duplicate at live
  split at live
  · rename_i eq
    let x : Codes b := ⟨read o u₀ w,live⟩
    have t : d.pass (v,spread o U x.val) := (congrArg (fun w => d.pass (v,w)) eq).mp ok
    rw [((d.detect hp _ _).mp t).1 u₀]
    exact eq
  contradiction

theorem exact_run (hp : Decodes P b) (hb : ∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1)
    (u₀ : U) :
    d.run u₀ (tmul (duplicate o u₀ b) (d.r.Y K)) = d.out.Y K := by
  funext v
  unfold run
  rw [Fintype.sum_eq_single (spread o U (d.code v u₀).val)]
  · rw [d.weight_cast hb,tmul_apply,dup_apply,d.out.Y_apply,d.agree hp u₀,d.r.Y_apply]
    have h := (hb (d.code v u₀).val).resolve_left (d.code v u₀).prop
    by_cases ok : d.pass (v,spread o U (d.code v u₀).val)
    · rcases h with h|h <;> simp [ok,h]
    simp [ok]
  intro w ne
  rw [d.weight_cast hb,tmul_apply]
  by_cases pass : d.pass (v,w)
  · have zero : duplicate o u₀ b w = 0 :=
      by_contra fun live => ne (d.unique_word hp u₀ v w pass live)
    simp [zero]
  simp [pass]

end Decoder
end AtgCheck.Flux
