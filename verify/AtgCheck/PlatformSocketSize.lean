import AtgCheck.PlatformRig
import AtgCheck.PlatformReportBudget

/-! A binary setting fits a single physical bucket, including padding.
Reserve one instruction table for the digit test after all guards. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Socket
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Filter
open scoped Classical

variable (b : Budget) (D : ℕ → ℕ) (n : ℕ)
def rows := (4*h n+2)+(4*h n+2)+1+D n+1
def span := H b.K n * (2*rows D n+1)
def cost := 412*(span b D n+(rows D n+2)+1)+12

theorem enough : 2*rows D n+1 ≤ span b D n :=
  Nat.le_mul_of_pos_left _ Hpos

theorem block : b.Q n ∣ span b D n := dvd_mul_of_dvd_left (b.qp n) _

theorem tiny (slow : Slow J (fun n => D n)) : Slow J (fun n => cost b D n) := by
  have m : Slow J (fun n => rows D n) := by
    simp only [rows,Nat.cast_add,Nat.cast_one]
    simpa only [Nat.cast_add,Nat.cast_one] using ((((exponent_bits.add exponent_bits).add (Slow.const J 1)).add slow).add
      (Slow.const J 1))
  have l : Slow J (fun n => span b D n) := by
    simp only [span,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    exact (Hslow b.K).mul (((Slow.const J 2).mul m).add (Slow.const J 1))
  simp only [cost,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact ((Slow.const J 412).mul ((l.add (m.add (Slow.const J 2))).add
    (Slow.const J 1))).add (Slow.const J 12)

theorem capacity (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, span b D n ≤ b.limit n ∧ span b D n ≤ b.pw n ∧
      T n*cost b D n ≤ b.B n ∧ cost b D n ≤ Series.P b.A n ∧ cost b D n ≤ b.L n := by
  have sm := Tslow.mul (tiny b D slow)
  filter_upwards [(b.pins _ (Spare.slow sm b.A)).le,
    (Spare.slow sm (b.A+(b.K-10*b.c))).le,(Spare.slow sm b.A).le,
    (Spare.slow sm b.c₀).le] with n h c a u
  have l : T n * cost b D n ≤ b.limit n := by exact_mod_cast h
  have r : cost b D n ≤ pin b.A b.r n := Nat.le_of_mul_le_mul_left l Tpos
  have y : span b D n ≤ cost b D n := by unfold cost; omega
  refine ⟨y.trans ((Nat.le_mul_of_pos_left _ Tpos).trans l),
    (y.trans r).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)),?_,?_,?_⟩
  · exact_mod_cast c
  · apply Nat.le_of_mul_le_mul_left _ (Tpos (n:=n))
    change _ ≤ e b.A n
    exact_mod_cast a
  · apply Nat.le_of_mul_le_mul_left _ (Tpos (n:=n))
    change _ ≤ e b.c₀ n
    exact_mod_cast u

end AtgCheck.Feedback.Bridge.Socket
