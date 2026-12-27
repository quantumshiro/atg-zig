import AtgCheck.TagRouteAdvance

/-! An evolving network with per-cell histories. Each local action cuts current demand bundles exactly. All numerical filtering is computed by the transition, outside the cell. -/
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

structure Stage (p : Parameters) {I : Type} [Fintype I] (Y : I → Type) (l : ℕ) where
  Hist : I → Type
  [finite : ∀ i, Fintype (Hist i)]
  meter (i : I) : Hist i → Meter l
  read (i : I) : Hist i → Y i → ℤ
  bounded (h : ∀ i, Hist i) : (Meter.join (fun i => meter i (h i))).bounded p

attribute [instance] Stage.finite

namespace Stage
variable [Fintype I] {Y : I → Type} (S : Stage p Y l)

abbrev Plan := ∀ i, S.Hist i
def tally (h : S.Plan) := Meter.join (fun i => S.meter i (h i))
def term (h : S.Plan) (x : ∀ i, Y i) :=
  (S.tally h).scalar p * ∏ i, (S.read i (h i) (x i):ℚ)
def value (x : ∀ i, Y i) := ∑ h, S.term h x

def start (p : Parameters) (H : I → Type) [∀ i, Fintype (H i)]
    (read : ∀ i, H i → Y i → ℤ) : Stage p Y 0 where
  Hist := H
  meter _ _ := ⟨0,0,0,0,0,0,0⟩
  read := read
  bounded _ i := Fin.elim0 i

lemma input (p : Parameters) (H : I → Type) [∀ i, Fintype (H i)]
    (read : ∀ i, H i → Y i → ℤ) (x : ∀ i, Y i) :
    (start p H read).value x = ∏ i, ∑ h, (read i h (x i):ℚ) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun h _ => ?_
  have ok : ((start p H read).tally h).accepts p := fun i => Fin.elim0 i
  rw [term,Meter.scalar,if_pos ok,Meter.exponent,Fintype.sum_empty,
    zpow_zero,one_mul]
  rfl

structure Action where
  atCell (i : I) : S.Hist i → Socket p (Y i)
  correct (i : I) (h : S.Hist i) (x : Y i) :
    (S.read i h x:ℚ) = (atCell i h).value x
  width (h : S.Plan) : ∑ i, (atCell i (h i)).sumWidth ≤ p.mass

end Stage
end Digit

end AtgCheck.TagRoute
