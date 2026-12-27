import AtgCheck.TagRouteSwitchboard

/-! Tagged external pins on an arbitrary real frame. Every tag and data pin is at the origin, and each of the two catalyst ends lies on the prescribed axis. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (axis : Z → Fin k)
  {g w : ℕ}

def external (g w : ℕ) : Tensor.Layout F (Packet g w Z) :=
  let e := Tensor.Layout.atom (0:F) (Fin (2^g) → Fin (2^g))
  let d := Tensor.Layout.atom (0:F) (Fin (2^g) → Bits w)
  let f (b : Bool) := Tensor.Layout.pi (fun i => Tensor.Layout.atom (φ (dir (b,axis i))) Bool)
  (e.prod (d.prod (d.prod ((f true).prod (f false))))).comap coordinates

lemma atEnds (x y : Packet g w Z) (s : F) :
    (external φ axis g w).rel s x y ↔
      (s = 0 → x.tag = y.tag) ∧
      (s = 0 → x.input = y.input) ∧
      (s = 0 → x.output = y.output) ∧
      (∀ i, s = φ (dir (true,axis i)) → x.left i = y.left i) ∧
      (∀ i, s = φ (dir (false,axis i)) → x.right i = y.right i) := Iff.rfl

lemma anchors (g w : ℕ) : (external φ axis g w).supp ⊆ Space.terminals φ := by
  rintro s ⟨x,y,e⟩
  by_contra u
  have f : s ≠ 0 := fun h => u (h ▸ show (0:F) ∈ Space.terminals φ from mem_insert_self ..)
  have r (i : Axis k) : s ≠ φ (dir i) :=
    fun h => u (h.symm ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  exact e ((atEnds ..).mpr ⟨fun a => (f a).elim,fun a => (f a).elim,
    fun a => (f a).elim,fun _ a => (r _ a).elim,fun _ a => (r _ a).elim⟩)

def cell (J : Type) (g w : ℕ) := Tensor.Layout.pi (fun _ : J => external φ axis g w)

lemma support (J : Type) (g w : ℕ) :
    (cell φ axis J g w).supp ⊆ Space.terminals φ := by
  rintro s ⟨x,y,e⟩
  obtain ⟨j,u⟩ := not_forall.mp e
  exact anchors φ axis g w ⟨x j,y j,u⟩

end Call

end AtgCheck.TagRoute
