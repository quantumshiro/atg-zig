import AtgCheck.FeedbackDepth

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

variable {f g i : ℕ → ℝ}

theorem Spare.margin {u : ℝ} (s : Spare f g) (p : 0 < u)
    (h : ∀ᶠ n in atTop, g n ≤ u*i n) : Spare f i := by
  intro d hd
  filter_upwards [s (d/u) (by positivity),h] with n a q
  exact a.trans ((mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ d/u)).trans_eq
    (by rw [←mul_assoc,div_mul_cancel₀ _ p.ne']))

variable (b : Budget)

lemma pins (f : ℕ → ℝ) (p : Spare f (fun n => e b.A n)) :
    Spare f (fun n => b.limit n) :=
  p.margin (show 0 < (2:ℝ)^b.r by positivity)
    (b.eventual.mono fun n hn => by rw [←hn.exact,mul_comm])

lemma valuesE (p : Spare f (fun n => e b.A n)) : Spare f (fun n => b.E n) :=
  p.margin (show (0:ℝ)<128 by norm_num)
    (b.eventual.mono fun n hn => by exact_mod_cast hn.lower)

lemma valuesX (p : Spare f (fun n => e b.A n)) : Spare f b.X :=
  (b.pins _ p).margin (show (0:ℝ)<512 by norm_num)
    (b.eventual.mono fun n hn => by linarith only [hn.range.2.1])

lemma basic_small : 20*(b.c:ℝ) - b.K + b.c < 0 := by
  have v : 100*(b.c:ℝ) < b.K := by exact_mod_cast b.bundle
  linarith only [v,Nat.cast_nonneg (α:=ℝ) b.c]

/-- This bound includes any fixed power hᶜ through the tile checks,
output messages and the controller interpreter. -/
theorem side : Spare (fun n => (b.m n:ℝ)*hp b.c n) (fun n => e b.A n) := by
  apply (relative b.A b.basic_small).eq
  · filter_upwards [b.values] with n g
    rw [g.steps,add]
  exact Eventually.of_forall fun n => (zero b.A n).symm

theorem steps : Spare (fun n => b.m n) (fun n => e b.A n) :=
  b.side.lhs (Eventually.of_forall fun _ =>
    le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (Nat.cast_nonneg _)))

theorem selector {d : ℕ → ℕ} (s : Slow J (fun n => d n)) :
    Spare (fun n => ((b.m n+1+d n:ℕ):ℝ)) b.X := by
  apply b.valuesX
  simpa only [Nat.cast_add,Nat.cast_one] using
    b.steps.add (Spare.slow ((Slow.const J 1).add s) b.A) |>.lhs
      (i:=fun n => (b.m n:ℝ)+1+d n) (Eventually.of_forall fun _ => (add_assoc ..).le)

/-- The main communication beyond X* takes a vanishing fraction
of the active word. -/
theorem messages : Spare (fun n => (b.S n:ℝ)*hp (-0.01) n) (fun n => b.limit n) := by
  have t := relative b.A (show 2*b.ε + -0.01 < 0 by linarith only [b.tail])
  apply b.pins _ ((t.const (show (0:ℝ)<2 by norm_num)).bound ?_ ?_)
  · filter_upwards [b.main] with n h
    rw [←add,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h hp_pos.le
  exact Eventually.of_forall fun n => (zero b.A n).le

theorem traffic : ∀ᶠ n in atTop,
    b.X n + b.S n * hp (-0.01) n < (b.limit n:ℝ)/128 ∧
    b.X n + b.S n * hp (-0.01) n + b.m n * hp b.c n ≤ (b.limit n:ℝ)/64 := by
  filter_upwards [b.eventual,b.messages (1/512) (by norm_num),
    b.pins _ b.side (1/128) (by norm_num)] with n h a t
  have l := Nat.cast_pos (α:=ℝ) |>.mpr (b.lpos n)
  constructor <;> linarith only [a,t,h.range.2.2,l]

end Budget
end AtgCheck.Feedback
