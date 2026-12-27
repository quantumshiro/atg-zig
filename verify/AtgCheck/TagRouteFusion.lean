import AtgCheck.TagRouteRecord

/-! Disjoint union of arbitrary simultaneous cell substitutions. Separate cells can use unrelated finite alphabets and repetition counts. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

structure Fusion (p : Parameters) (I : Type) [Fintype I] where
  unit : I → Blocks p
  limit : ∑ i, ∑ j, (unit i).n j * ((unit i).label j).w ≤ p.mass

namespace Fusion
variable [Fintype I] (F : Fusion p I)

def all : Blocks p where
  Site := Σ i, (F.unit i).Site
  n j := (F.unit j.1).n j.2
  label j := (F.unit j.1).label j.2
  limit := by simpa [Fintype.sum_sigma] using F.limit

abbrev Codes := ∀ i, (F.unit i).Code
abbrev Words := ∀ i, (F.unit i).Word
abbrev Pins := ∀ i, (F.unit i).Input

def code : F.Codes ≃ F.all.Code where
  toFun h j := h j.1 j.2
  invFun h i j := h ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def join : F.Words ≃ F.all.Word where
  toFun w j := w j.1.1 ⟨j.1.2,j.2⟩
  invFun w i j := w ⟨⟨i,j.1⟩,j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ports (x : F.Pins) : F.all.Input := fun j => x j.1.1 ⟨j.1.2,j.2⟩

lemma hist (w : F.Words) :
    F.all.hist (F.join w) = F.code (fun i => (F.unit i).hist (w i)) := rfl

lemma group {R : Type} [AddCommMonoid R] (h : F.Codes)
    (f : ∀ i j, ((F.unit i).label j).Letter → R) :
    F.all.amount (F.code h) (fun j => f j.1 j.2) =
      ∑ i, (F.unit i).amount (h i) (f i) :=
  Fintype.sum_sigma (α:=fun i => (F.unit i).Site)
    (fun j => Histogram.collect (fun a => (h j.1 j.2 a).val) (f j.1 j.2))

lemma mul {R : Type} [CommMonoid R] (f : ∀ i, (F.unit i).tray.Index → R) :
    (∏ j : F.all.tray.Index, f j.1.1 ⟨j.1.2,j.2⟩) =
      ∏ i, ∏ j, f i j := by
  let e : F.all.tray.Index ≃ Σ i, (F.unit i).tray.Index :=
    ⟨fun j => ⟨j.1.1, j.1.2, j.2⟩,fun j => ⟨⟨j.1,j.2.1⟩,j.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.prod_sigma (fun j : Σ i, (F.unit i).tray.Index => f j.1 j.2)]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma data (x : F.Pins) (w : F.Words) :
    F.all.tray.sumBits (F.join w) (F.ports x) =
    ∏ i, (F.unit i).tray.sumBits (w i) (x i) :=
  F.mul fun i j => ((F.unit i).tray.block j).entry (w i j) (x i j)

lemma target (x : F.Pins) :
    (∏ j, (F.all.tray.block j).demand (F.ports x j)) =
      ∏ i, ∏ j, ((F.unit i).tray.block j).demand (x i j) :=
  F.mul fun i j => ((F.unit i).tray.block j).demand (x i j)

end Fusion
end Digit

end AtgCheck.TagRoute
