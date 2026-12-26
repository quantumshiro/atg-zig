import AtgCheck.StageDescentSlow

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! The exact integer scales of §§9–15. We use n=log₂ h throughout.
Subtraction in the exponent of P is exact past the proved threshold. -/

def N : Scale := ⟨id,tendsto_id⟩
def h (n : ℕ) := 2^n
def J : Scale := ⟨h,tendsto_pow_atTop_atTop_of_one_lt (by decide)⟩
def V (n : ℕ) := 2^(h n)
def T (n : ℕ) := 2^(n^4)
def H (K n : ℕ) := 2^(n*K)
def P (A n : ℕ) := 2^(h n - n*A)
def e (A n : ℕ) := T n * P A n
def hp (a : ℝ) := power N a

variable {n A K : ℕ} {a b : ℝ}

lemma hpos : 0 < h n := by unfold h; positivity
lemma Vpos : 0 < V n := by unfold V; positivity
lemma Tpos : 0 < T n := by unfold T; positivity
lemma Hpos : 0 < H K n := by unfold H; positivity
lemma Ppos : 0 < P A n := by unfold P; positivity
lemma epos : 0 < e A n := Nat.mul_pos Tpos Ppos

lemma hreal (n : ℕ) : (h n : ℝ) = (2:ℝ)^n := by simp [h]
lemma Vreal (n : ℕ) : (V n : ℝ) = power J 1 n := by simp [V,power,J,Scale.n]
lemma Hpow (K n : ℕ) : H K n = (h n)^K := pow_mul ..
lemma hp_real (a : ℝ) (n : ℕ) : hp a n = (h n : ℝ)^a := by
  rw [hp,power,hreal, mul_comm,Scale.n,Real.rpow_natCast_mul (by norm_num)]
  rfl

lemma hp_nat (A n : ℕ) : hp A n = (H A n : ℝ) := by
  rw [hp_real, Real.rpow_natCast, Hpow, Nat.cast_pow]

lemma hp_pos : 0 < hp a n := power.pos
lemma hp_unit (ha : 0 ≤ a) : 1 ≤ hp a n := power.unit ha
lemma hp_add : hp (a+b) n = hp a n * hp b n := power.add
lemma hp_neg : hp (-a) n = (hp a n)⁻¹ := power.neg
lemma hp_top (ha : 0 < a) : Tendsto (hp a) atTop atTop := power.atTop N ha

lemma before (A : ℕ) : ∀ᶠ n in atTop, n*A ≤ h n := by
  filter_upwards [(Super.exp N).dominates ((Poly.scale N).mul (Poly.const N A))] with n hn
  change (n:ℝ)*A ≤ (2:ℝ)^n at hn
  unfold h
  exact_mod_cast hn

lemma enough (d : ℕ) : ∀ᶠ n : ℕ in atTop, d*n^2 ≤ n^4 := by
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [show n^4 = n^2*n^2 by ring]
  exact Nat.mul_le_mul_right _ (hn.trans (by nlinarith))

lemma room (A : ℕ) : ∀ᶠ n : ℕ in atTop, n*A ≤ n^4 := by
  filter_upwards [enough A] with n hn
  rw [mul_comm]
  exact (Nat.mul_le_mul_left A (by nlinarith : n ≤ n^2)).trans hn

theorem divisibility (K : ℕ) : ∀ᶠ n in atTop, H K n ∣ T n :=
  (room K).mono (fun _ hn => Nat.pow_dvd_pow 2 hn)

lemma e_eq (A : ℕ) : ∀ᶠ n in atTop, e A n * H A n = T n * V n := by
  filter_upwards [before A] with n hn
  rw [e, mul_assoc, P, H, ← pow_add, Nat.sub_add_cancel hn]
  rfl

lemma e_lower (A : ℕ) : ∀ᶠ n in atTop, V n ≤ e A n := by
  filter_upwards [e_eq A,room A] with n he hr
  apply Nat.le_of_mul_le_mul_right _ (Hpos (K:=A) (n:=n))
  rw [he,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)

lemma e_upper (A n : ℕ) : e A n ≤ T n * V n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem Tslow : Slow J (fun n => T n) := by
  intro a ha
  filter_upwards [(Super.exp N).dominates
    (((Poly.scale N).pow 4).mul (Poly.const N a⁻¹))] with n hn
  change (n:ℝ)^4 * a⁻¹ ≤ (2:ℝ)^n at hn
  rw [← div_eq_mul_inv, div_le_iff₀ ha] at hn
  rw [T,Nat.cast_pow,Nat.cast_ofNat,abs_of_pos (by positivity),← Real.rpow_natCast,power]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change _ ≤ a*(h n : ℝ)
  rw [hreal,mul_comm]
  exact_mod_cast hn

lemma hslow : Slow J (fun n => h n) := Slow.poly (Poly.scale J)

lemma hp_slow (a : ℝ) : Slow J (hp a) := by
  obtain ⟨d,hd⟩ := exists_nat_gt a
  apply (hslow.pow d).le
  filter_upwards with n
  exact ⟨hp_pos.le, (power.mono hd.le).trans_eq (by rw [←hp,hp_nat,Hpow,Nat.cast_pow])⟩

lemma e_large (A : ℕ) : Tendsto (fun n => (e A n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (power.atTop J zero_lt_one)
  filter_upwards [e_lower A] with n hn
  rw [← Vreal]
  exact_mod_cast hn

lemma super (A : ℕ) : Super J (fun n => e A n) := by
  apply (power.super J zero_lt_one).mono
  filter_upwards [e_lower A] with n hn
  rw [← Vreal]
  exact_mod_cast hn

end Series
end AtgCheck.StageDescent
