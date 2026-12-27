import AtgCheck.TagRouteCable

/-! Cut any selected subset of live bits. The unselected ends are still checked in the old contraction. The next kernel leaves every returned variable demand open. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

structure Cut (p : Substitution.Parameters) (A : Cable k) where
  op : Blocks p
  place : A.Pins → op.Input
  spare : A.Pins → ℤ
  signed (y : A.Pins) : |spare y| ≤ 1
  recover (y : A.Pins) : (A.delta y:ℚ) =
    spare y * ∏ i, (op.tray.block i).demand (place y i)

namespace Cut
variable (Q : Cut p A)

def use (q : Table X A.Pins) : Socket p X where
  op := Q.op
  Cut := A.Pins
  place a _ := Q.place a
  sign a x := q (x,a)*Q.spare a

theorem correct (q : Table X A.Pins) (x : X) :
    (eval q A.delta x:ℚ) = (Q.use q).value x := by
  rw [Socket.value]
  simp only [eval,Socket.need,use,Int.cast_sum,Int.cast_mul,Q.recover,mul_assoc]
  rfl

theorem cost {q : Table X A.Pins} (h : mass q n) (x : X) :
    (∑ y, |((Q.use q).sign y x:ℝ)|) ≤ (2:ℝ)^n := by
  refine le_trans ?_ (h x)
  change (∑ y, |((q (x,y)*Q.spare y:ℤ):ℝ)|) ≤ _
  refine sum_le_sum fun i _ => ?_
  rw [Int.cast_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast Q.signed i)

def realizes (c : Q.op.Choice) (g : Table A.Pins B.Pins) :=
  ∀ i, eval g B.delta i = Q.spare i * Q.op.weight c.val (Q.place i)

theorem replace (q : Table X A.Pins) (c : Q.op.Choice) {g : Table A.Pins B.Pins}
    (r : Q.realizes c g) :
    eval (mul q g) B.delta = (Q.use q).after c := by
  rw [connect]
  funext x
  rw [eval]
  change (∑ y : A.Pins, q (x,y)*eval g B.delta y) =
    ∑ y : A.Pins, q (x,y)*Q.spare y*Q.op.weight c.val (Q.place y)
  exact sum_congr rfl fun i _ => by rw [r,mul_assoc]

end Cut
end Kernel

end AtgCheck.TagRoute
