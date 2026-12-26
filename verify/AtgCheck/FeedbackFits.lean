import AtgCheck.FeedbackAllocate

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

open Balance
variable (b : Budget) {I : Type} [Fintype I] {n : ℕ}

namespace Assignment
variable {b} {j : b.Table I n} (x : b.Assignment j)

lemma upper (u : Fin (T n)) (d : Coord b.k) {cap : ℝ}
    (h : (↑(∑ i, j.coord (b.Q n) i d):ℝ) ≤ cap) :
    (↑(∑ i ∈ Relay.set x.owner u, j.coord (b.Q n) i d):ℝ) ≤
      2*(cap/T n) + power J 0.8 n := by
  let z := mean (T n) (fun i => (j.coord (b.Q n) i d:ℝ))
  have v := (abs_le.mp (x.fair u d)).2
  have l : z ≤ cap/T n := by
    rw [Nat.cast_sum] at h
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  have m : 0 ≤ z := by unfold z mean; positivity
  rw [Nat.cast_sum]
  linarith only [v,l,mul_le_mul_of_nonneg_right b.rho_le m,
    power.mono (J:=J) (i:=n) (by norm_num : (0.7:ℝ) ≤ 0.8)]

/-- Actual balanced loads are charged once. The two additional
charges cover the common interpreter and gathering of all ports.
The port overhead is per interval for instructions and per pin for
the worker's bit operations. -/
def Fits (common : ℝ) :=
  ∀ u,
    ((↑(∑ i ∈ Relay.set x.owner u, j.auxiliary i):ℝ) +
      common + (Series.P b.A n:ℝ)/b.Q n * hp b.c n ≤ (b.B n:ℝ)/T n) ∧
    ((↑(∑ i ∈ Relay.set x.owner u, j.work i):ℝ) +
      common + (Series.P b.A n:ℝ)*hp b.c n ≤ b.L n)

end Assignment

structure Caps (j : b.Table I n) : Prop where
  individual : ∀ i d, (j.coord (b.Q n) i d:ℝ) ≤ power J 0.6 n
  traffic : 64*(∑ i, ∑ z, j.links i z) ≤ b.limit n
  work : (↑(∑ i, j.work i):ℝ) ≤ b.S n * hp b.c n
  headers : (↑(∑ i, j.auxiliary i):ℝ) ≤ b.D n * hp b.c n

theorem fits {f : ℕ → ℝ} (common : Slow J f) :
    ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] [LinearOrder I] (j : b.Table I n),
      b.Caps j → ∃ x : b.Assignment j, x.Fits (f n) := by
  filter_upwards [b.allocate,common.bound (by norm_num : (0:ℝ)<0.8),
    b.instructions (1/2) (by norm_num),b.worker_time (1/2) (by norm_num)] with n g h y w
  intro I _ _ j c
  obtain ⟨x⟩ := g _ j c.individual c.traffic
  have pn := hp_pos (n:=n) (a:=b.c)
  have p := Nat.cast_nonneg (α:=ℝ) (Series.P b.A n)
  have q := Nat.cast_pos (α:=ℝ) |>.mpr (b.qpos n)
  refine ⟨x,fun u => ⟨?_,?_⟩⟩
  · have t := x.upper u (.inr (.inr true)) c.headers
    simp only [Jobs.coord] at t
    rw [div_mul_eq_mul_div] at y
    linarith only [t,y,h,show 0 ≤ (Series.P b.A n:ℝ)/b.Q n * hp b.c n by positivity]
  have t := x.upper u (.inr (.inl ())) c.work
  simp only [Jobs.coord] at t
  rw [div_mul_eq_mul_div] at w
  linarith only [t,w,h,mul_nonneg p pn.le]

end Budget
end AtgCheck.Feedback
