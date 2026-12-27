import AtgCheck.TagRouteAvailable

/-! A family of parent racks witnesses the public enabled-volume cap. The raw bound is 25U, including the incomplete groups at every parent. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

open Substitution
variable {p : Parameters} (B : Budget p l)

structure Routing (B : Budget p l) (R : Meter l) (J : Type) [Fintype J]
    (n b h w : ℕ) (t : ℝ) where
  rack : J → Rack n b h w
  width : (w:ℝ) ≤ t
  height : B.child = 2*h*w
  volume : p.U = Fintype.card J * (n*(b:ℝ))
  counted : R.enabled = ∑ i, (rack i).enabled
  covered : (∑ i, ∑ j, (((rack i).segment j:ℝ)+t)) ≤ B.transport R

namespace Routing
variable [Fintype J] {B} {R : Meter l} (A : Routing B R J n b h w t)

include A in
theorem packed : B.packed R := by
  rw [Budget.packed,Budget.volume,A.counted,A.height,A.volume]
  have e := Rack.total A.rack A.width
  push_cast at e ⊢
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left A.covered (by norm_num)) le_rfl)

include A in
theorem certify (pass : R.accepts p) (main : B.main R) (core : B.layout R) :
    B.allow R :=
  B.check R pass main core A.packed

include A in
theorem full (pass : R.accepts p) (main : B.main R) (core : B.layout R)
    (e : ¬ B.discard R) : B.volume R ≤ 25*p.U :=
  B.physical R (A.certify pass main core) e A.packed

end Routing
end Packing

end AtgCheck.TagRoute
