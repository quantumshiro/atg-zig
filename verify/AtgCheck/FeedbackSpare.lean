import AtgCheck.FeedbackScale

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! An upper little-o relation, applied below to nonnegative costs.
The quantifier allows the same proof to pay fixed interpreter factors,
sorting constants and an arbitrary fixed margin. -/

def Spare (f g : ℕ → ℝ) :=
  ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, f n ≤ d*g n

namespace Spare
variable {f g i j : ℕ → ℝ} {u v : ℝ}

theorem le (s : Spare f g) : ∀ᶠ n in atTop, f n ≤ g n := by simpa using s 1 zero_lt_one

theorem lt (s : Spare f g) (h : ∀ n, 0 < g n) : ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [s (1/2) (by norm_num)] with n k
  linarith only [k,h n]

theorem add (s : Spare f g) (t : Spare i g) : Spare (fun n => f n+i n) g := by
  intro d h
  filter_upwards [s _ (half_pos h),t _ (half_pos h)] with n a b
  linarith only [a,b]

theorem const (s : Spare f g) (h : 0 < u) : Spare (fun n => u*f n) g := by
  intro d p
  filter_upwards [s (d/u) (by positivity)] with n hn
  exact (mul_le_mul_of_nonneg_left hn h.le).trans_eq (by rw [←mul_assoc,mul_div_cancel₀ _ h.ne'])

theorem bound (s : Spare f g) (l : ∀ᶠ n in atTop, i n ≤ f n)
    (r : ∀ᶠ n in atTop, g n ≤ j n) : Spare i j := by
  intro d p
  filter_upwards [s d p,l,r] with n k a b
  exact a.trans (k.trans (mul_le_mul_of_nonneg_left b p.le))

theorem lhs (s : Spare f g) (l : ∀ᶠ n in atTop, i n ≤ f n) :
    Spare i g := s.bound l (Eventually.of_forall fun _ => le_rfl)
theorem rhs (s : Spare f g) (r : ∀ᶠ n in atTop, g n ≤ j n) :
    Spare f j := s.bound (Eventually.of_forall fun _ => le_rfl) r

theorem eq (s : Spare f g) (l : ∀ᶠ n in atTop, i n = f n)
    (r : ∀ᶠ n in atTop, j n = g n) : Spare i j :=
  s.bound (l.mono fun _ h => h.le) (r.mono fun _ h => h.ge)

theorem mul (s : Spare f g) (p : ∀ n, 0 ≤ i n) :
    Spare (fun n => i n * f n) (fun n => i n * g n) := by
  intro d h
  filter_upwards [s d h] with n a
  exact (mul_le_mul_of_nonneg_left a (p _)).trans_eq (mul_left_comm ..)

theorem div (s : Spare f g) (p : ∀ n, 0 < i n) :
    Spare (fun n => f n / i n) (fun n => g n / i n) := by
  intro d h
  filter_upwards [s d h] with n a
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right a (p _).le

theorem overhead {J : AtgCheck.Transfer.Growth.Scale} (hf : Slow J f) (h : u < v) :
    Spare (fun n => f n*power J u n) (power J v) := by
  intro d p
  filter_upwards [(hf.ratio (sub_pos.mpr h)).eventually_le_const p] with n h₁
  rw [div_le_iff₀ power.pos] at h₁
  exact (mul_le_mul_of_nonneg_right h₁ power.pos.le).trans_eq
    (by rw [mul_assoc,←power.add,sub_add_cancel])

theorem power {J : AtgCheck.Transfer.Growth.Scale} (h : u < v) :
    Spare (power J u) (power J v) := by simpa using overhead (Slow.const J 1) h

theorem smaller (hf : Slow J f) (A : ℕ) (h : u < 1) :
    Spare (fun n => f n*StageDescent.power J u n) (fun n => e A n) :=
  (overhead hf h).rhs ((e_lower A).mono fun n hn => by rw [←Vreal]; exact_mod_cast hn)

theorem slow (hf : Slow J f) (A : ℕ) : Spare f (fun n => e A n) := by
  simpa only [StageDescent.power.zero,mul_one] using smaller hf A zero_lt_one

end Spare
end Budget
end AtgCheck.Feedback
