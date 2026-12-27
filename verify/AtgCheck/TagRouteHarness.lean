import AtgCheck.TagRoutePanel

/-! Regrouping bit pairs preserves both the equality factors and their locations. These equivalences implement the concatenation and splitting of bundles. -/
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

variable {A B C : Cable k}

structure Wiring (A B : Cable k) where
  toEquiv : B.Bit ≃ A.Bit
  ends : ∀ i b, A.endAt (toEquiv i) b = B.endAt i b

namespace Wiring
variable (e : Wiring A B)

def reverse : Wiring B A where
  toEquiv := e.toEquiv.symm
  ends i b := by rw [← e.ends,e.toEquiv.apply_symm_apply]

def pins : A.Pins ≃ B.Pins :=
  Equiv.arrowCongr e.toEquiv.symm (Equiv.refl _)

theorem equal (x : A.Pins) : B.equal (e.pins x) ↔ A.equal x :=
  (e.toEquiv.surjective.forall (p:=fun i => x i false = x i true)).symm

theorem preserves (x : A.Pins) : B.delta (e.pins x) = A.delta x := by
  rw [delta,e.equal,delta]

theorem routed : (A.layout φ).Local (B.layout φ) e.pins := by
  intro s x y g
  rw [B.rel φ]
  intro i b h
  exact (A.rel φ _ _ _).mp g (e.toEquiv i) _ (by rw [e.ends]; exact h)

end Wiring

def add (A B : Cable k) : Cable k where
  Bit := A.Bit ⊕ B.Bit
  endAt := Sum.elim A.endAt B.endAt

def pack (A B : Cable k) : A.Pins × B.Pins ≃ (A.add B).Pins where
  toFun x := Sum.elim x.1 x.2
  invFun y := (y ∘ Sum.inl,y ∘ Sum.inr)
  left_inv _ := rfl
  right_inv y := funext fun i => by rcases i with _|_ <;> rfl

theorem split (x : A.Pins × B.Pins) :
    (A.add B).delta (A.pack B x) = A.delta x.1 * B.delta x.2 := by
  have e : (A.add B).equal (A.pack B x) ↔ A.equal x.1 ∧ B.equal x.2 :=
    ⟨fun a => ⟨fun i => a (.inl i),fun i => a (.inr i)⟩,fun a i => by
      rcases i with i|i
      · exact a.1 i
      exact a.2 i⟩
  rw [delta,e,delta,delta]
  split_ifs <;> simp_all

theorem combined :
    ((A.layout φ).prod (B.layout φ)).Local ((A.add B).layout φ) (A.pack B) := by
  intro s x y e i
  rcases i with i|i
  · exact e.1 i
  exact e.2 i

theorem apart :
    ((A.add B).layout φ).Local ((A.layout φ).prod (B.layout φ)) (A.pack B).symm :=
  fun _ _ _ h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩

end Cable

end AtgCheck.TagRoute
