import AtgCheck.PlatformWord
import AtgCheck.PlatformLoopRun

/-! The long word costs d additional header bits. Those bits already
count as report fields, so there is room for d additional comparisons. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Source
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Filter
open scoped Classical

variable {b : Budget} {D : ℕ → ℕ} {n : ℕ} {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (y : Display u.Input frame.Index (V n) (D n)) (f : Word ((h n)^2) → Bool)

def budget (D : ℕ → ℕ) (n : ℕ) := D n + (h n)^2

def catalog := Menu.fixed (card f) (fun _ => 0) (task f y) n

def recipe (p : Loopback.Plan b (budget D) n)
    (header : Menu.width n ((h n)^2) ≤ b.D n)
    (agree : ∀ port x, y.graph port x = (f port.2.1).toNat) :
    Loopback.Plan.Recipe (D:=D) p y where
  catalog := catalog y f
  capacity := ⟨header,fun _ => by
    change ((0:ℕ):ℝ) ≤ _
    rw [Nat.cast_zero]
    exact add_nonneg (b.Xpos _).le (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)⟩
  pass := Menu.exact (card f) (fun _ => 0) (task f y) n _ _ _ (expand f y agree)
  room k := by
    apply le_trans _ (Socket.enough b (budget D) n)
    change 0+(2*((4*h n+2+(h n)^2)+1+y.a.bits+1)+1) ≤ _
    have := y.short
    unfold Socket.rows budget
    omega
  gates k := gates u f k.val.2
  count k := by
    change (∑ j : Option Unit, (gates u f k.val.2 j).length) ≤
      (4*h n+2+(h n)^2)+1+y.a.bits+1+1
    rw [count]
    omega
  gate k port x o w owner r := score f y (pow_pos hpos _) k.val.2 port x o w owner r

theorem width : Slow J (fun n => ((h n)^2:ℕ)) := by
  simp only [Nat.cast_pow]
  exact hslow.pow 2

theorem ready (b : Budget) (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, Nonempty (Loopback.Plan b (budget D) n) ∧
      Menu.width n ((h n)^2) ≤ b.D n := by
  have room : Slow J (fun n => budget D n) := by
    simp only [budget,Nat.cast_add]
    exact slow.add width
  exact (Loopback.generated b room).and (Menu.room b width)

end AtgCheck.Feedback.Bridge.Dispatch.Source
