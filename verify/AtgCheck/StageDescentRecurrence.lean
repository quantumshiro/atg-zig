import AtgCheck.StageDescentOccupancy

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Exact solution of the affine size recurrence in Theorem 9.1.
The target is checked before each descent to respect its size domain. -/

structure Rate where
  a : ℝ
  κ : ℝ
  ε : ℝ
  pos : 0 < κ
  routing : 10*κ < a
  goal : 8*κ < ε

namespace Rate
variable (r : Rate) {n A j : ℕ} {x y : ℝ}

def choose (a ε : ℝ) (ha : 0 < a) (he : 0 < ε) : Rate where
  a := a
  κ := min (a/20) (ε/16)
  ε := ε
  pos := by positivity
  routing := by linarith [min_le_left (a/20) (ε/16)]
  goal := by linarith [min_le_right (a/20) (ε/16)]

def drop := r.a-4*r.κ
lemma positive : 0 < r.drop := by unfold drop; linarith [r.pos,r.routing]
lemma half : 0 < r.ε/2 := by linarith [r.pos,r.goal]
lemma spare : 0 < r.ε/2-4*r.κ := by linarith [r.goal]
lemma first : 0 < r.a := by linarith [r.pos,r.routing]

theorem rounds (A : ℕ) : ∃ j : ℕ, (A:ℝ) < j*r.drop := by
  obtain ⟨j,h⟩ := exists_nat_gt (A / r.drop)
  exact ⟨j,(div_lt_iff₀ r.positive).mp h⟩

def q := hp (-r.drop)
def t := hp (4*r.κ)
def target (A n : ℕ) := e A n * hp (r.ε/2) n
def startCap (A n : ℕ) := (e A n:ℝ)*hp A n

def next (A n : ℕ) (Y : ℝ) := D A r.a n Y * r.t n
def cap (A n j : ℕ) :=
  (e A n:ℝ) * (hp (A - j*r.drop) n + r.t n / (1-r.q n))

theorem affine (A n : ℕ) (Y : ℝ) :
    r.next A n Y = r.q n * Y + (e A n:ℝ)*r.t n := by
  unfold next D t q drop
  rw [show -(r.a - 4*r.κ) = -r.a+4*r.κ by ring,hp_add]
  ring

lemma mono (h : x ≤ y) : r.next A n x ≤ r.next A n y := by
  rw [affine, affine]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by exact hp_pos.le)) _

theorem recurrence (small : r.q n ≤ 1/2) :
    r.next A n (r.cap A n j) = r.cap A n (j+1) := by
  have d : 0 < 1-r.q n := by linarith
  rw [affine, cap, cap, Nat.cast_add, Nat.cast_one,
    show (A:ℝ)-(j+1)*r.drop = (A-j*r.drop)+(-r.drop) by ring, hp_add]
  change _ = e A n * (hp _ n * r.q n + _)
  field_simp
  ring

theorem initial (small : r.q n ≤ 1/2) : startCap A n ≤ r.cap A n 0 := by
  rw [startCap,cap,Nat.cast_zero,zero_mul,sub_zero]
  have t : 0 < r.t n := hp_pos
  have d : 0 < 1-r.q n := by linarith
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem target_low : (e A n:ℝ) ≤ r.target A n :=
  le_mul_of_one_le_right (by positivity) (hp_unit r.half.le)

theorem thresholds : ∀ᶠ n in atTop, r.q n ≤ 1/2 ∧ 3*r.t n ≤ hp (r.ε/2) n := by
  filter_upwards [(hp_top r.positive).eventually (eventually_ge_atTop 2),
    (hp_top r.spare).eventually (eventually_ge_atTop 3)] with n h k
  constructor
  · rw [q,hp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have ht : 0 ≤ r.t n := hp_pos.le
  apply (mul_le_mul_of_nonneg_right k ht).trans
  unfold t
  rw [← hp_add,sub_add_cancel]

lemma shrink (h : r.q n ≤ 1/2) (k : 3*r.t n ≤ hp (r.ε/2) n)
    (large : r.target A n ≤ y) : r.next A n y ≤ y := by
  rw [affine]
  have hy := (Nat.cast_nonneg _).trans (r.target_low.trans large)
  have ht : 0 ≤ r.t n := hp_pos.le
  have he := Nat.cast_nonneg (α:=ℝ) (e A n)
  unfold target at large
  nlinarith only [large,mul_le_mul_of_nonneg_left k he,mul_nonneg he ht,
    mul_le_mul_of_nonneg_right h hy]

theorem done (h : r.q n ≤ 1/2) (k : 3*r.t n ≤ hp (r.ε/2) n)
    (hj : (A:ℝ) ≤ j*r.drop) : r.cap A n j ≤ r.target A n := by
  have e0 : hp (A-j*r.drop) n ≤ 1 :=
    (power.mono (sub_nonpos.mpr hj)).trans_eq power.zero
  have t0 : 1 ≤ r.t n := hp_unit (by linarith [r.pos])
  have e1 : r.t n / (1-r.q n) ≤ 2*r.t n := by
    rw [div_le_iff₀ (show 0 < 1-r.q n by linarith)]
    nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith : hp (A-j*r.drop) n+
    r.t n / (1-r.q n) ≤ hp (r.ε/2) n) (Nat.cast_nonneg (e A n))

end Rate
end Series
end AtgCheck.StageDescent
