import AtgCheck.FeedbackPrecision

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! The first comparison charges all selector words at once. Every
common denominator and shift fits the original E-dependent barrier. -/

variable (b : Budget)

theorem reserve : Spare (fun n => ((b.m n+1:ℕ):ℝ)) (fun n => b.E n) := by
  simpa using b.valuesE (b.steps.add (Spare.slow (Slow.const J 1) b.A))

theorem gap {δ Δ : ℝ} (d : 0 < δ) (p : 0 < Δ) (width : 512*Δ < δ*2^b.r) :
    ∀ᶠ n in atTop, (b.controller n).bits ≤ 800*b.E n ∧
      Δ*(b.controller n).bits ≤ δ/2*b.E n := by
  filter_upwards [b.eventual,b.reserve.le,b.reserve.const p (δ/4) (by positivity)]
    with n g l h
  have m : b.m n+1 ≤ b.E n := by exact_mod_cast l
  constructor
  · change b.m n+1+b.limit n ≤ _
    have := g.sparse
    omega
  change Δ*((b.m n+1+b.limit n:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,mul_add]
  linarith only [g.gap d width,h]

theorem denom (u : ℕ) : ∀ᶠ n in atTop, b.grid u n ≤ (b.E n)^2 := by
  filter_upwards [b.eventual,denominator (Hslow u) b.A] with n g k
  rw [grid,mul_comm (e b.A n)]
  exact_mod_cast k _ g.lower

theorem many (a : ℕ) : ∀ᶠ n in atTop, a ≤ b.E n := by
  filter_upwards [(b.valuesE (Spare.slow (Slow.const J a) b.A)).le] with n k
  exact_mod_cast k

theorem barrier {δ Δ : ℝ} (u : ℕ) (d : 0 < δ) :
    ∀ᶠ n in atTop, max 2 (6*Δ) * Poles.overhead (b.grid u n) (b.E n) < δ/2*b.E n := by
  filter_upwards [((b.loss u).1.const (show 0 < max 2 (6*Δ) by positivity))
    (δ/4) (by positivity)] with n h
  exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [d])
    (Nat.cast_pos.mpr (b.Epos n)))

end Budget
end AtgCheck.Feedback
