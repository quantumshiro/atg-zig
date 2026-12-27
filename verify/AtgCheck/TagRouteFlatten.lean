import AtgCheck.TagRouteSignTable

/-! Bit-level endpoint wiring for the bundled powers of the template lemma. Binary equality on each flattened cable is exactly the original bundled request. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {T : Tray p} {op : Blocks p}

open Motif Motif.Picture Templates

namespace Codec
variable {S D E : Type} [Fintype S] [Fintype D] [Fintype E]
  {G : Picture D E} {q j h s : ℕ} {B : Ball S D E} {R : G.Book q m}
  (ok : Digit.Input.Fits p R B s ρ)

abbrev LayerAt (k : ℕ) := AtgCheck.Probe.Layer k

def band (z : S → LayerAt k) (e : D → Bool → S) (u : D → ℕ) : Cable k where
  Bit := Σ i, Fin (u i)
  endAt i b := z (e i.1 b)

def assemble (z : S → LayerAt k) (e : D → Bool → S) (u : D → ℕ) :
    (band z e u).Pins ≃ Stamp.Pins u where
  toFun x i b j := x ⟨i,j⟩ b
  invFun y i b := y i.1 b i.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] in
lemma attach (z : S → LayerAt k) (e : D → Bool → S) (u : D → ℕ)
    (x : (band z e u).Pins) :
    ((band z e u).delta x:ℚ) = Stamp.ask (assemble z e u x) := by
  have h : (band z e u).equal x ↔
      ∀ i, assemble z e u x i false = assemble z e u x i true :=
    ⟨fun g i => funext fun j => g ⟨i,j⟩,fun g i => congrFun (g i.1) i.2⟩
  rw [Cable.delta,Stamp.ask,h]
  simp

omit [Fintype S] in
lemma grouped (z : S → LayerAt k) (e : D → Bool → S) (u : D → ℕ)
    (x y : (band z e u).Pins) (site : S)
    (h : ((band z e u).layout φ).rel (Space.spot φ (z site)) x y) :
    (Stamp.rim e u).rel site (assemble z e u x) (assemble z e u y) := by
  intro i b v
  change site = e i b at v
  subst site
  exact funext fun j => h ⟨i,j⟩ b rfl

variable (z : S → LayerAt k)

def demand (G : Picture D E) (B : Ball S D E) (q m : ℕ) :=
  Cable.bundle (fun _ : Fin m => band z (edge B) (G.release q))

def source (G : Picture D E) (B : Ball S D E) (q m : ℕ)
    (x : (demand z G B q m).Pins) : G.Target q m := fun i =>
  assemble z (edge B) (G.release q) (Cable.unfoldPins
    (fun _ : Fin m => band z (edge B) (G.release q)) x i)

omit [Fintype S] [Fintype E] in
lemma read (x : (demand z G B q m).Pins) :
    ((demand z G B q m).delta x:ℚ) = G.task q m (source z G B q m x) := by
  have a := Cable.pieces (fun _ : Fin m => band z (edge B) (G.release q)) x
  change (demand z G B q m).delta x = _ at a
  rw [a,Int.cast_prod]
  exact prod_congr rfl fun i _ => attach z _ _ _

omit [Fintype S] [Fintype E] in
lemma atSite (x y : (demand z G B q m).Pins) (site : S)
    (h : ((demand z G B q m).layout φ).rel (Space.spot φ (z site)) x y) :
    (G.ports B q m).rel site (source z G B q m x) (source z G B q m y) :=
  fun i => grouped z _ _ _ _ _ (Cable.localPins φ _ i _ h)

end Codec
end Kernel

end AtgCheck.TagRoute
