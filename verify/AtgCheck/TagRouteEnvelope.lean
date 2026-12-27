import AtgCheck.TagRouteRam

/-! Uniform expansion control over an arbitrary number of radix passes. Padding contributes at most another full copy of the original input, even at the last block of each pass. -/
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

def extra (r b : ℕ) := (r+2)*b

structure Envelope (q b r n j : ℕ) : Prop where
  block : 0 < q
  pack : 0 < b
  nonzero : 0 < j
  overhead : 6*j*extra r b ≤ q
  last : 2*j*q ≤ n

namespace Envelope
variable {j : ℕ} (e : Envelope q b r n j)
include e

lemma extend : q ≤ n :=
  (Nat.le_mul_of_pos_left q (by have := e.nonzero; positivity : 0 < 2*j)).trans e.last

omit e in
lemma enlarge : (slots q b + (r+1))*b ≤ q + extra r b := by
  unfold extra
  linarith only [surplus q b]

lemma fit : (slots q b + (r+1))*b ≤ 2*q := by
  have small : extra r b ≤ q := (Nat.le_mul_of_pos_left _
    (by have := e.nonzero; positivity : 0 < 6*j)).trans e.overhead
  exact enlarge.trans (by omega)

lemma more (L : ℕ) : L ≤ Block.packets L q (r+1) b*b := by
  have a : q ≤ (slots q b + (r+1))*b :=
    (cover q e.pack).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact (cover L e.block).trans ((Nat.mul_le_mul_left _ a).trans_eq (by rw [Block.packets,Nat.mul_assoc]))

lemma one (old : L ≤ 2*n) :
    j*(Block.packets L q (r+1) b*b) ≤ j*L+n := by
  let B := slots L q
  have cap : B*q ≤ L+q := surplus L q
  have extraCap : 6*(B*(j*extra r b)) ≤ 3*n := by
    linarith only [Nat.mul_le_mul_left B e.overhead,cap,old,e.extend]
  have z := Nat.mul_le_mul_left B (enlarge (q:=q) (r:=r) (b:=b))
  change j*(B*(slots q b + (r+1))*b) ≤ _
  linarith only [Nat.mul_le_mul_left j z,Nat.mul_le_mul_left j cap,extraCap,e.last]

theorem range {i : ℕ} (a : i ≤ j) :
    n ≤ Iteration.length q b r n i ∧ Iteration.length q b r n i ≤ 2*n ∧
    j*Iteration.length q b r n i ≤ (j+i)*n := by
  induction i with
  | zero => simp [Iteration.length]; omega
  | succ i ih =>
    obtain ⟨u,v,w⟩ := ih (Nat.le_of_succ_le a)
    have z : j*Iteration.length q b r n (i+1) ≤ (j+(i+1))*n := by
      rw [Iteration.length]
      exact (e.one v).trans (by linarith only [w])
    refine ⟨?_,?_,z⟩
    · rw [Iteration.length]
      exact u.trans (e.more _)
    apply Nat.le_of_mul_le_mul_left _ e.nonzero
    linarith only [z,Nat.mul_le_mul_right n a]

end Envelope
end Radix

end AtgCheck.TagRoute
