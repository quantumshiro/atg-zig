import AtgCheck.FeedbackAdvice

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

variable (b : Budget)

lemma growth : 0 < (b.c:ℝ) ∧ (b.c₀:ℝ) < b.c ∧ 10*(b.c:ℝ) < b.A := by
  exact ⟨Nat.cast_pos.mpr b.cpos,by exact_mod_cast b.basic,by exact_mod_cast b.factor⟩

lemma headers : Spare (fun n => b.D n * hp b.c n) (fun n => b.B n) := by
  have a : b.c - (b.K:ℝ) + b.c < 10*b.c - (b.K:ℝ) := by linarith only [b.growth.1]
  exact (relative b.A a).eq
    (b.values.mono fun _ v => by rw [v.advice,add]) (b.values.mono fun _ v => v.auxiliary)

lemma auxiliary : Spare (fun n => b.B n * hp b.c n) (fun n => b.m n) := by
  have a : 10*b.c - (b.K:ℝ) + b.c < 20*b.c - (b.K:ℝ) := by linarith only [b.growth.1]
  exact (relative b.A a).eq
    (b.values.mono fun _ v => by rw [v.auxiliary,add]) (b.values.mono fun _ v => v.steps)

lemma time : Spare (fun n => b.D n * hp b.c n) (fun n => b.m n) := by
  have a : b.c - (b.K:ℝ) + b.c < 20*b.c - (b.K:ℝ) := by linarith only [b.growth.1]
  exact (relative b.A a).eq
    (b.values.mono fun _ v => by rw [v.advice,add]) (b.values.mono fun _ v => v.steps)

theorem plan : Spare (fun n => b.D n * hp b.c n + b.B n * hp b.c n + (h n:ℝ)^2)
    (fun n => b.m n) := (b.time.add b.auxiliary).add (Spare.slow (hslow.pow 2) _)

theorem branch : ∀ᶠ n in atTop, b.D n+1 ≤ b.m n := by
  filter_upwards [b.time.lt (fun _ => Nat.cast_pos.mpr epos)] with n hn
  have e' : (b.D n:ℝ) < b.m n :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (Nat.cast_nonneg _))).trans_lt hn
  exact Nat.succ_le_of_lt (by exact_mod_cast e')

lemma payload : Spare (fun n => b.S n * hp b.c n) (fun n => (T n:ℝ)*b.L n) := by
  have c : 1 ≤ (b.c:ℝ) := by exact_mod_cast b.cpos
  have g : 2*b.ε+b.c < b.A-(b.c₀:ℝ) := by
    linarith only [b.growth.2.1,b.growth.2.2,c,b.tail]
  apply ((relative b.A g).const (by norm_num : (0:ℝ)<2)).bound
  · filter_upwards [b.main] with n hn
    rw [←add,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hn hp_pos.le
  exact b.values.mono fun _ v => v.workers.ge

lemma all_pins : Spare (fun n => (e b.A n:ℝ)*hp b.c n)
    (fun n => (T n:ℝ)*b.L n) :=
  b.payload.lhs (Eventually.of_forall fun n => mul_le_mul_of_nonneg_right (b.base n) hp_pos.le)

lemma ports : Spare (fun n => (e b.A n:ℝ)/b.Q n * hp b.c n) (fun n => b.B n) :=
  b.headers.lhs (b.intervals_fit.mono fun _ hn => mul_le_mul_of_nonneg_right hn hp_pos.le)

lemma unpaired (A : ℕ) :
    Spare (power J 0.8) (fun n => (e A n:ℝ)/T n) := by
  intro d p
  filter_upwards [Spare.smaller Tslow A (by norm_num : (0.8:ℝ)<1) d p] with n hn
  rw [←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr Tpos),mul_comm]
  exact hn

/-- All quantities are per processor, after balancing and splitting
the packed strings at their actual interval boundaries. -/
theorem instructions : Spare (fun n =>
    (b.D n:ℝ)/T n * hp b.c n + power J 0.8 n + (Series.P b.A n:ℝ)/b.Q n * hp b.c n)
    (fun n => (b.B n:ℝ)/T n) := by
  have pos (n) := (Nat.cast_pos (α:=ℝ)).mpr (Tpos (n:=n))
  apply Spare.add
  · apply Spare.add _ (unpaired _)
    apply (b.headers.div pos).lhs
    exact Eventually.of_forall fun _ => (div_mul_eq_mul_div ..).le
  apply (b.ports.div pos).lhs
  filter_upwards with n
  rw [e,Nat.cast_mul]
  have := pos n
  have q := Nat.cast_pos (α:=ℝ) |>.mpr (b.qpos n)
  exact le_of_eq (by field_simp)

theorem worker_time : Spare (fun n =>
    (b.S n:ℝ)/T n * hp b.c n + power J 0.8 n + Series.P b.A n * hp b.c n)
    (fun n => b.L n) := by
  have pos (n) := (Nat.cast_pos (α:=ℝ)).mpr (Tpos (n:=n))
  have cap (n) : (T n:ℝ)*b.L n / T n = b.L n := mul_div_cancel_left₀ _ (pos n).ne'
  apply Spare.add
  · apply Spare.add
    · exact (b.payload.div pos).eq (Eventually.of_forall fun _ => div_mul_eq_mul_div ..)
        (Eventually.of_forall fun n => (cap n).symm)
    apply (unpaired b.c₀).rhs
    filter_upwards with n
    rw [e,Nat.cast_mul]
    exact (cap n).le
  apply (b.all_pins.div pos).eq _ (Eventually.of_forall fun n => (cap n).symm)
  filter_upwards with n
  rw [e,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (pos n).ne']

end Budget
end AtgCheck.Feedback
