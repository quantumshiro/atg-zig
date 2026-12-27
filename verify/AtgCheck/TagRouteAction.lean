import AtgCheck.TagRouteStage

/-! One evolving contraction. Histories extend by a realizable histogram for each cell. Only the combined public record determines which prior paths can contribute. -/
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

namespace Stage.Action
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} (A : S.Action)

def batch (h : S.Plan) : Batch p Y := ⟨fun i => A.atCell i (h i),A.width h⟩

abbrev Child (i : I) := Σ a, (A.atCell i a).op.Choice

def grow : Stage p Y (l+1) where
  Hist := A.Child
  meter i h :=
    let B := (A.atCell i h.1).op
    (S.meter i h.1).append (B.shift h.2.val) (B.low h.2.val) (B.high h.2.val)
  read i h := (A.atCell i h.1).after h.2
  bounded h :=
    (A.batch (fun i => (h i).1)).level (fun i => S.meter i (h i).1)
      (fun i => (h i).2) (S.bounded _)

abbrev Series := Σ h : S.Plan, (A.batch h).Order

def split : A.Series ≃ A.grow.Plan where
  toFun u i := ⟨u.1 i,u.2 i⟩
  invFun h := ⟨fun i => (h i).1,fun i => (h i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Paths := Σ h : S.Plan, (A.batch h).Cut

def data (a : A.Paths) (x : ∀ i, Y i) :=
  if (S.tally a.1).accepts p then (A.batch a.1).sign a.2 x else 0

def admits := ∀ x, (∑ a, |(A.data a x:ℝ)|) ≤ 2^(p.b*p.U)

def path (a : A.Paths) (x : ∀ i, Y i) := (A.batch a.1).path (S.tally a.1).exponent a.2 x

lemma profiles (h : S.Plan) (u : (A.batch h).Order) :
    (A.grow.tally (A.split ⟨h,u⟩)).scalar p =
      if (S.tally h).accepts p then (A.batch h).fusion.scale (S.tally h).exponent u else 0 :=
  (A.batch h).scalar (fun i => S.meter i (h i)) u

end Stage.Action
end Digit

end AtgCheck.TagRoute
