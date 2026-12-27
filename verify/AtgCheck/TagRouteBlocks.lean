import AtgCheck.TagRouteRetained

/-! Copies of each motif share a histogram. At most (J+1)^alphabet choices suffice per motif, including records with no realizing order. -/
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

structure Blocks (p : Parameters) where
  Site : Type
  [finite : Fintype Site]
  n : Site → ℕ
  label : Site → Strip p
  limit : ∑ i, n i * (label i).w ≤ p.mass

attribute [instance] Blocks.finite

namespace Blocks
open Histogram
variable (A : Blocks p)

def tray : Tray p where
  Index := Σ i, Fin (A.n i)
  block i := A.label i.1
  mass := by simpa [Fintype.sum_sigma] using A.limit

abbrev Code := ∀ i, (A.label i).Letter → Fin (A.n i+1)
abbrev Input := A.tray.Input
abbrev Word := A.tray.Word

def order (w : A.Word) (i : A.Site) : Fin (A.n i) → (A.label i).Letter :=
  fun j => w ⟨i,j⟩

def hist (w : A.Word) : A.Code :=
  fun i a => ⟨counts (A.order w i) a,Nat.lt_succ_of_le (by simpa using bounded (A.order w i) a)⟩

lemma codes : Fintype.card A.Code = ∏ i, (A.n i+1) ^ Fintype.card (A.label i).Letter := by
  simp [Code,Fintype.card_pi]

def amount {R : Type} [AddCommMonoid R] (h : A.Code) (f : ∀ i, (A.label i).Letter → R) :=
  ∑ i, collect (fun a => (h i a).val) (f i)

lemma additive {R : Type} [AddCommMonoid R] (w : A.Word)
    (f : ∀ i, (A.label i).Letter → R) :
    A.amount (A.hist w) f = ∑ i : A.tray.Index, f i.1 (w i) := by
  change _ = ∑ i : Σ i, Fin (A.n i), f i.1 (w i)
  rw [Fintype.sum_sigma,amount]
  exact sum_congr rfl fun i _ => Histogram.total (A.order w i) (f i)

def low (h : A.Code) := A.amount h (fun i => (A.label i).low)
def high (h : A.Code) := A.amount h (fun i => (A.label i).high)
def shift (h : A.Code) := A.amount h (fun i => (A.label i).shift)
def keep (h : A.Code) := (A.low h:ℝ) ≤ p.δ*p.U ∧ (A.high h:ℝ) ≤ p.δ*p.U

lemma same (w : A.Word) :
    A.keep (A.hist w) ↔ A.tray.keep w := by
  rw [keep,low,high,additive,additive]
  rfl

lemma exponent (w : A.Word) : A.shift (A.hist w) = A.tray.sumPower w :=
  A.additive w _

end Blocks
end Digit

end AtgCheck.TagRoute
