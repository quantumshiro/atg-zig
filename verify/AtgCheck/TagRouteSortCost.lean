import AtgCheck.TagRouteEnvelope

/-! All delayed slots in one pass, including both calls per block and every lifted bottom sort, cost at most 14 times the original record count. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

structure Plan (q b r n j g a : ℕ) : Prop extends Envelope q b r n j where
  height : 2*q = 2^g
  large : 4 ≤ g
  many : 2^g*b ≤ n
  growth : 2*n ≤ (2^g)^a
  spare : 8*a^8 ≤ b

namespace Plan
variable {j i : ℕ} (P : Plan q b r n j g a)

def packets (q b r n i : ℕ) :=
  Block.packets (Iteration.length q b r n i) q (r+1) b

def calls (q b r n i : ℕ) (w : Column.Work) :=
  2*slots (Iteration.length q b r n i) q + w.calls

include P in
theorem bounds (e : i < j) :
    2^g ≤ packets q b r n i ∧ packets q b r n i ≤ (2^g)^a ∧
    packets q b r n i * b ≤ 2*n ∧
    slots (Iteration.length q b r n i) q * 2^g ≤ 6*n := by
  have next := P.toEnvelope.range (i:=i+1) e
  have lo : 2^g*b ≤ packets q b r n i*b := P.many.trans next.1
  have up : packets q b r n i*b ≤ 2*n := next.2.1
  refine ⟨Nat.le_of_mul_le_mul_right lo P.pack,
    (Nat.le_mul_of_pos_right _ P.pack).trans (up.trans P.growth),up,?_⟩
  rw [← P.height]
  linarith only [surplus (Iteration.length q b r n i) q,
    (P.toEnvelope.range e.le).2.1,P.toEnvelope.extend]

include P in
theorem hardware (e : i < j) :
    ∃ w, Column.Plan g (Nat.clog 2 (packets q b r n i)) w ∧
      calls q b r n i w * 2^g ≤ 14*n ∧
      ∀ f : Fin (packets q b r n i) → Fin (r+1), ∃ y,
        Column.Circuit (Tag.device (Column.Key (Fin (r+1)) (packets q b r n i)) g) w
          (Column.pad (r:=2^Nat.clog 2 (packets q b r n i)) f) y ∧
        ∀ k, y (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) _) k) =
          ↑(toLex (f (Stable.perm f k),Stable.perm f k)) := by
  obtain ⟨u,v,top,first⟩ := P.bounds e
  obtain ⟨w,h,l,c⟩ := Device.lifted (d:=r+1) P.large u v
  refine ⟨w,h,?_,c⟩
  unfold calls
  linarith only [l,Nat.mul_le_mul_left (packets q b r n i) P.spare,first,top]

end Plan
end Radix

end AtgCheck.TagRoute
