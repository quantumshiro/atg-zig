import AtgCheck.TagRouteCollection

/-! One physical bit has two independently accessible endpoints. Their equality is imposed only at closure, so selected wires can be cut before substitution. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Cable (k : ℕ) where
  Bit : Type
  [finite : Fintype Bit]
  endAt : Bit → Bool → AtgCheck.Probe.Layer k

attribute [instance] Cable.finite

namespace Cable
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (A : Cable k)

abbrev Pins := A.Bit → Bool → Bool
def layout := Tensor.Layout.pi (fun i => Tensor.Layout.pi
  (fun b => Tensor.Layout.atom (Space.spot φ (A.endAt i b)) Bool))
def cost := ∑ i, dist (Space.spot φ (A.endAt i false)) (Space.spot φ (A.endAt i true))
def equal (y : A.Pins) := ∀ i, y i false = y i true
def delta (y : A.Pins) := if A.equal y then (1:ℤ) else 0

lemma card : Fintype.card A.Pins = 2^(2*Fintype.card A.Bit) := by
  simp [Pins,pow_mul]

lemma rel (s : F) (x y : A.Pins) :
    (A.layout φ).rel s x y ↔ ∀ i b, Space.spot φ (A.endAt i b) = s → x i b = y i b := by
  simp [layout,eq_comm]

lemma support : (A.layout φ).supp ⊆ Space.terminals φ := by
  rintro s ⟨x,y,e⟩
  rw [A.rel φ] at e
  push Not at e
  obtain ⟨i,b,rfl,_⟩ := e
  cases A.endAt i b <;> simp [Space.spot,Space.terminals]

def bit (b : Bool) : Fin 2 := if b then 1 else 0

lemma link (x : A.Pins) (i : A.Bit) :
    wire (Fin 2) ℝ (bit (x i false),bit (x i true)) =
      if x i false = x i true then (1:ℝ) else 0 := by
  cases x i false <;> cases x i true <;> simp [wire,bit]

def network : Space.Network (A.layout φ) where
  Line := A.Bit
  Gate := Empty
  State := Unit
  ends i := (Space.spot φ (A.endAt i false),Space.spot φ (A.endAt i true))
  point := Empty.elim
  board := Tensor.Layout.atom 0 _
  bit x i := (bit (x.1 i false),bit (x.1 i true))
  factor := Empty.elim
  positioned i := by
    intro s x y e
    have d := (A.rel φ s _ _).mp e.1
    exact ⟨fun h => congrArg bit (d i false h.symm), fun h => congrArg bit (d i true h.symm)⟩
  gate i := i.elim

lemma identity (x : A.Pins) : (A.network φ).run x = A.delta x := by
  let : Unique (A.network φ).State := inferInstanceAs (Unique Unit)
  let : IsEmpty (A.network φ).Gate := inferInstanceAs (IsEmpty Empty)
  rw [Space.Network.run,Fintype.sum_unique]
  simp only [Fintype.prod_empty,mul_one]
  change ∏ i, wire (Fin 2) ℝ (bit (x i false),bit (x i true)) = _
  simp_rw [link]
  by_cases e : A.equal x
  · simp [delta,e,show ∀ i, x i false = x i true from e]
  rw [delta,if_neg e,Int.cast_zero]
  obtain ⟨i,h⟩ := not_forall.mp e
  exact prod_eq_zero (mem_univ i) (if_neg h)

theorem price : Frame.cost (A.layout φ) (Kernel.value A.delta) (A.cost φ) := by
  rw [show Kernel.value A.delta = (A.network φ).run from funext fun x => (A.identity φ x).symm]
  exact (A.network φ).cost

end Cable

end AtgCheck.TagRoute
