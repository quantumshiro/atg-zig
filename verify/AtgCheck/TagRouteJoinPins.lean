import AtgCheck.TagRouteBundle

/-! Local copying of the unselected endpoints costs nothing. Alternative orderings of incoming and outgoing bundles give site-preserving permutations of pins. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Cable
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (A : Cable k)

variable {A B C D : Cable k} {L : Tensor.Layout F X}

def agree (x y : A.Pins) := if x=y then (1:ℤ) else 0

lemma copies {f g : X → A.Pins} (a : L.Local (A.layout φ) f)
    (b : L.Local (A.layout φ) g) :
    L.Pure (Kernel.value fun x => agree (f x) (g x)) := by
  let t := fun i : A.Bit × Bool => fun x : X =>
    if f x i.1 i.2 = g x i.1 i.2 then (1:ℝ) else 0
  have d (i : A.Bit × Bool) : L.At (Space.spot φ (A.endAt i.1 i.2)) (t i) := by
    intro x y e
    unfold t
    rw [a _ e i.1 i.2 rfl,b _ e i.1 i.2 rfl]
  have e : Kernel.value (fun x => agree (f x) (g x)) = fun x => ∏ i, t i x := by
    funext x
    simp only [t,prod_boole,mem_univ,forall_const,Prod.forall,Kernel.value,agree,
      Int.cast_ite,Int.cast_one,Int.cast_zero,funext_iff]
  rw [e]
  exact Tensor.Layout.pure_prod (fun i _ => (d i).pure)

namespace Wiring
variable (e : Wiring (A.add B) (C.add D))

def shuffle : A.Pins × B.Pins ≃ C.Pins × D.Pins :=
  ((A.pack B).trans e.pins).trans (C.pack D).symm

theorem stays :
    ((A.layout φ).prod (B.layout φ)).Local ((C.layout φ).prod (D.layout φ)) e.shuffle :=
  (apart φ).comp ((e.routed φ).comp (combined φ))

theorem swap (x : A.Pins × B.Pins) :
    A.delta x.1 * B.delta x.2 = C.delta (e.shuffle x).1 * D.delta (e.shuffle x).2 := by
  rw [← split,← split,shuffle,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,e.preserves]

lemma contract (f : C.Pins → D.Pins → ℤ) :
    (∑ x : A.Pins, ∑ y : B.Pins, A.delta x * B.delta y *
      f (e.shuffle (x,y)).1 (e.shuffle (x,y)).2) =
      ∑ z : C.Pins, ∑ u : D.Pins, C.delta z * D.delta u * f z u := by
  rw [← Fintype.sum_prod_type (fun t : C.Pins × D.Pins =>
    C.delta t.1*D.delta t.2*f t.1 t.2),← e.shuffle.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg (· * _) (e.swap (x,y))

end Wiring
end Cable

end AtgCheck.TagRoute
