import AtgCheck.TagRouteOutput

/-! An exact cut of outstanding bundles. A cell supplies its own boundary indices, signs and motif data. Empty replacements permit padding to the common step count. -/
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

structure Socket (p : Parameters) (X : Type) where
  op : Blocks p
  Cut : Type
  [finite : Fintype Cut]
  place : Cut → X → op.Input
  sign : Cut → X → ℤ

attribute [instance] Socket.finite

namespace Socket
variable (Q : Socket p X)

def need (a : Q.Cut) (x : X) :=
  ∏ j, (Q.op.tray.block j).demand (Q.place a x j)

def value (x : X) :=
  ∑ a, (Q.sign a x:ℚ) * Q.need a x

def terms (h : Q.op.Choice) (a : Q.Cut) (x : X) :=
  Q.sign a x * Q.op.weight h.val (Q.place a x)

def after (h : Q.op.Choice) (x : X) := ∑ a, Q.terms h a x

def sumWidth := ∑ i, Q.op.n i * (Q.op.label i).w

def skip (p : Parameters) (f : X → ℤ) : Socket p X where
  op := ⟨Empty,Empty.elim,Empty.elim,by simp⟩
  Cut := Unit
  place _ _ j := j.1.elim
  sign _ := f

lemma skip_value (p : Parameters) (f : X → ℤ) (x : X) :
    (skip p f).value x = f x := by
  let : IsEmpty (skip p f).op.tray.Index := ⟨fun i => i.1.elim⟩
  let : Unique (skip p f).Cut := inferInstanceAs (Unique Unit)
  rw [value,Fintype.sum_unique,need,Fintype.prod_empty,mul_one]
  rfl

end Socket

structure Batch (p : Parameters) {I : Type} [Fintype I] (Y : I → Type) where
  socket : ∀ i, Socket p (Y i)
  width : ∑ i, (socket i).sumWidth ≤ p.mass

namespace Batch
variable [Fintype I] {Y : I → Type} (B : Batch p Y)

def fusion : Fusion p I := ⟨fun i => (B.socket i).op,B.width⟩

abbrev Cut := ∀ i, (B.socket i).Cut
abbrev Order := B.fusion.Choices

def sign (a : B.Cut) (x : ∀ i, Y i) := ∏ i, (B.socket i).sign (a i) (x i)
def localPins (a : B.Cut) (x : ∀ i, Y i) : B.fusion.Pins :=
  fun i => (B.socket i).place (a i) (x i)

def path (j : ℤ) (a : B.Cut) (x : ∀ i, Y i) :=
  B.fusion.all.tray.path j (B.fusion.ports (B.localPins a x))

theorem exact (j : ℤ) (x : ∀ i, Y i) :
    (∑ a, (B.sign a x:ℚ) * (B.path j a x).exactValue) =
      (2:ℚ)^j * ∏ i, (B.socket i).value (x i) := by
  simp only [Socket.value,Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [path,Path.exactValue,Tray.path]
  rw [sign,Int.cast_prod,prod_mul_distrib,mul_left_comm]
  exact congrArg (fun z => (2:ℚ)^j * ((∏ i, ((B.socket i).sign (a i) (x i):ℚ)) * z))
    (B.fusion.target (B.localPins a x))

end Batch
end Digit

end AtgCheck.TagRoute
