import AtgCheck.FluxMidpoint

/-! Simultaneous copy tests. Each one can act on local readings from
an arbitrary layout. The complete family has a single returned bundle. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

open Interpolation
variable {E J K X : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

structure Guard (K : Type) [RCLike K] (J : Type) [Fintype J]
    (s a : Finset E) (y : E) (cap err : ℝ) where
  tags : Bundle E
  test : Lookup a J tags
  alphabet : Type
  [fin : Fintype alphabet]
  [ne : Nonempty alphabet]
  spec : MaskCost K s a y cap err (@id J) tags test alphabet

namespace Guard
attribute [instance] fin ne
variable [RCLike K] [Fintype J] {s a : Finset E} {y : E} {cap err : ℝ}
    (t : Guard K J s a y cap err)

def gate (g : a → X → J) (d : X → J) (k : X → t.tags.Index) (x : X) : K :=
  if t.test (((fun i => g i x),d x),k x) then 1 else 0

lemma price [Finite X] [Nonempty J] (ha : a ⊆ s) (hy : y ∈ s)
    {L : Layout E X} {g : a → X → J} {d : X → J} {k : X → t.tags.Index}
    (hg : ∀ i : a, L.At i (g i)) (hd : L.At y d) (hk : L.Local t.tags.layout k) :
    Cost W s (tensorObj L (t.gate g d k))
      ((W (insert y a) - W a)*bits J + err + t.tags.charge W) := by
  have sub : insert y a ⊆ s := Finset.insert_subset hy ha
  let f : ↥(insert y a) → E := Subtype.val
  have sites : Set.range f = (↑(insert y a) : Set E) := Subtype.range_coe
  intro π hp
  have fee : Fits π (Raw.label K f t.alphabet).obj
      ((W (insert y a) - W a)*bits J + err + t.tags.charge W) := by
    intro _
    rw [Price.label,width_value π sites]
    exact (mul_le_mul_of_nonneg_right (Test.fee hp sub) (bits_nonneg _)).trans t.spec.charge
  let loc := output (stations a J) y J t.tags
  let w : ((a → J) × J) × t.tags.Index → K := fun v => if t.test v then 1 else 0
  have hr : (Raw.label K f t.alphabet).obj.Res (tensorObj loc w) := t.spec.supply
  apply (fee.res hr).res
  refine res_pull (f := fun x => (((fun i => g i x),d x),k x)) ?_ (fun _ => rfl)
  intro z x x' e
  refine ⟨⟨?_,?_⟩,hk z e⟩
  · rintro i rfl; exact hg i _ _ e
  · rintro rfl; exact hd _ _ e

end Guard

end AtgCheck.Flux
