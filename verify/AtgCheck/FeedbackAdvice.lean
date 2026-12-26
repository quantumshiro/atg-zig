import AtgCheck.FeedbackTileSize

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! Bounds for fixed advice, the public term description, incidence
records and the dense-output interval table. The exponent c dominates
all basic exponents. A half-power suffices for rounding and the U₀
intervals of a single bundle. -/

lemma intervals_bound (n : ℕ) : (U₀ n:ℝ) ≤ hp 0.05 n := by
  have r : (↑(n/20:ℕ):ℝ)*20 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 20
  change _ ≤ (2:ℝ)^((0.05:ℝ)*n)
  rw [U₀,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable (b : Budget) {f : ℕ → ℝ}

def basicPower := (b.c:ℝ)-0.5

theorem graph : Spare (fun n => (b.s n:ℝ) * hp 0.05 n * hp b.basicPower n)
    (fun n => b.D n) := by
  have p : 2*b.ε+0.05+b.basicPower < b.c := by
    unfold basicPower
    linarith only [b.tail]
  intro d h
  filter_upwards [b.main,b.values, (relative b.A p).const
    (show (0:ℝ)<2 by norm_num) d h] with n g v l
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (Hpos (K:=b.K) (n:=n)))
  rw [←mul_assoc,←mul_assoc,←Nat.cast_mul,←S,mul_left_comm (H b.K n:ℝ),
    mul_comm (H b.K n:ℝ),v.advice,←hp_nat,add,sub_add_cancel]
  rw [←add,←add] at l
  apply le_trans _ l
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g
    (hp_pos (a:=0.05) (n:=n)).le) (hp_pos (a:=b.basicPower) (n:=n)).le
  simpa only [mul_assoc] using k

theorem description (hf : Slow J f) :
    Spare (fun n => b.s n * hp b.basicPower n + f n) (fun n => b.D n) := by
  apply Spare.add _ (Spare.slow hf _)
  apply b.graph.lhs
  filter_upwards with n
  gcongr
  · exact hp_pos.le
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (by norm_num))

theorem dense :
    Spare (fun n => (b.S n:ℝ)/b.Q n * hp b.basicPower n) (fun n => b.D n) := by
  apply b.graph.lhs
  filter_upwards with n
  have q : 0 < (b.Q n:ℝ) := Nat.cast_pos.mpr (b.qpos n)
  have eq : (b.S n:ℝ)/b.Q n = b.s n * (U₀ n:ℝ) := by
    rw [div_eq_iff q.ne',S,←b.intervals]
    push_cast
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (intervals_bound _) (Nat.cast_nonneg _)) hp_pos.le

theorem intervals_fit : ∀ᶠ n in atTop, (e b.A n:ℝ)/b.Q n ≤ b.D n := by
  filter_upwards [b.dense.le] with n hn
  have t : 0 ≤ b.basicPower := by
    have c : 1 ≤ (b.c:ℝ) := by exact_mod_cast b.cpos
    unfold basicPower
    linarith
  exact (div_le_div_of_nonneg_right (b.base n) (Nat.cast_nonneg _)).trans
    ((le_mul_of_one_le_right (by positivity) (hp_unit t)).trans hn)

theorem pairs : Spare (fun n => (T n:ℝ)^2) (fun n => b.D n) :=
  Spare.slow (Tslow.pow 2) _

theorem pair_pad : ∀ᶠ n in atTop, 2*T n*T n*b.Q n ≤ b.limit n := by
  filter_upwards [(b.pins _ (Spare.slow
    (((Slow.const J 2).mul (Tslow.pow 2)).mul (Hslow b.K)) b.A)).le] with n hn
  have m : b.Q n ≤ H b.K n := Nat.le_of_dvd Hpos (b.qp n)
  rw [pow_two,←mul_assoc] at hn
  exact (Nat.mul_le_mul_left _ m).trans (by exact_mod_cast hn)

end Budget
end AtgCheck.Feedback
