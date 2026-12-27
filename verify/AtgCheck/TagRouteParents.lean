import AtgCheck.TagRouteDecompose

/-! Initialize the network with m address permutations per cell. The unfiltered parent product is exactly the tag entry times the reserved identities, with coefficient bound one. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open Digit Stage Substitution
variable [Fintype I] [Fintype J] {U W K : Type}

abbrev Pins (I J U W K : Type) := I → J → Call U W K

def tensor (x : Pins I J U W K) := ∏ i, product (x i)

lemma unit (x : Pins I J U W K) : Coeff 0 (tensor x : ℚ) := by
  simp only [tensor,product,Int.cast_prod]
  apply Coeff.prod_zero
  intro i
  apply Coeff.prod_zero
  intro j
  rcases (x i j).sign with h|h
  · rw [h,Int.cast_zero]; exact Coeff.zero
  rw [h,Int.cast_one]; exact Coeff.one

variable [Fintype U]

def prepare (p : Parameters) (I J U W K : Type) [Fintype I] [Fintype J] [Fintype U] :
    Stage p (fun _ : I => J → Call U W K) 0 :=
  Stage.start p (fun _ => J → Equiv.Perm U)
    fun _ e x => ∏ j, (x j).fixed (e j)

theorem beginRun (p : Parameters) :
    Runs (fun x => (tensor x:ℚ)) (prepare p I J U W K) := by
  apply Runs.start
  funext x
  rw [prepare,Stage.input,tensor,Int.cast_prod]
  exact prod_congr rfl fun i _ => by rw [Call.pin,Int.cast_sum]

end Call

end AtgCheck.TagRoute
