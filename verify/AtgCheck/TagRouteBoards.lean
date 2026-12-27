import AtgCheck.TagRoutePattern

/-! Disjoint simultaneous digit tables on a labelled bundle. The old cut is just a site-preserving permutation to untouched pairs and the demand rows. -/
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

theorem Plates.situated {R : Plates k T} (h : ∀ i, (R.row i).situated φ) (w : T.Word) :
    ((R.target.layout φ).prod ((R.stock w).layout φ)).Pure (value (R.sign w)) := by
  let f := fun i (z : R.target.Pins × (R.stock w).Pins) =>
    (Cable.unfoldPins (fun j => (R.row j).target) z.1 i,
      Cable.unfoldPins (fun j => (R.row j).stock (w j)) z.2 i)
  have e : value (R.sign w) =
      (fun z => ∏ i, value ((R.row i).sign (w i)) (f i z)) := by
    funext z
    simp [value,sign,f]
  rw [e]
  refine Tensor.Layout.pure_prod (fun i _ => (h i (w i)).pull ?_)
  exact fun _ _ _ a =>
    ⟨Cable.localPins φ _ i _ a.1,Cable.localPins φ _ i _ a.2⟩

structure Board (op : Blocks p) (A : Cable k) where
  forms : Plates k op.tray
  rest : Cable k
  old : Cable.Wiring A (rest.add forms.target)

namespace Board
variable (D : Board op A)

def split := D.old.pins.trans (D.rest.pack D.forms.target).symm

lemma checked (x : A.Pins) : A.delta x =
    D.rest.delta (D.split x).1 * D.forms.target.delta (D.split x).2 := by
  rw [← Cable.split,split,Equiv.trans_apply,Equiv.apply_symm_apply,D.old.preserves]

def cut : Cut p A where
  op := op
  place x := D.forms.read (D.split x).2
  spare x := D.rest.delta (D.split x).1
  signed _ := by rw [Cable.delta];split <;> simp
  recover x := by rw [D.checked,Int.cast_mul,D.forms.bits]

lemma located : (A.layout φ).Local
    ((D.rest.layout φ).prod (D.forms.target.layout φ)) D.split :=
  (Cable.apart φ).comp (D.old.routed φ)

end Board
end Kernel

end AtgCheck.TagRoute
