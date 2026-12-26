import AtgCheck.FeedbackFits

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! Program and controller storage are disjoint from the rails and
both copies of the witness word. The exponent c₀ allows a factor
to spend h^c₀ gates for each step, including interpretation. -/

variable (b : Budget)

lemma factor_size : ∀ᶠ n in atTop, b.L n*H b.c₀ n = V n := by
  filter_upwards [before b.c₀] with n h
  rw [L,Series.P,H,←pow_add,Nat.sub_add_cancel h]
  rfl

lemma program : ∀ᶠ n in atTop, (h n)^2*T n ≤ b.B n := by
  filter_upwards [(Spare.slow ((hslow.pow 2).mul Tslow)
    (b.A+(b.K-10*b.c))).le] with n hn
  exact_mod_cast hn

lemma instructions_small : Spare (fun n => (b.B n:ℝ)/T n)
    (fun n => Series.P b.A n) := by
  have z : 10*(b.c:ℝ)-b.K < 0 := by linarith only [b.basic_small,b.growth.1]
  have l : Spare (fun n => b.B n) (fun n => e b.A n) :=
    (relative b.A z).eq (b.values.mono fun _ v => v.auxiliary)
      (Eventually.of_forall fun _ => (zero ..).symm)
  apply (l.div (fun _ => (Nat.cast_pos (α:=ℝ)).mpr Tpos)).rhs
  filter_upwards with n
  rw [e,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Tpos).ne']

theorem storage : ∀ᶠ n in atTop,
    (h n)^2 ≤ b.B n/T n ∧
    2*b.k*b.p n + b.pw n + b.B n/T n < Series.P b.A n := by
  filter_upwards [b.eventual,b.program,b.instructions_small (1/2) (by norm_num)]
    with n a p h
  have t : 0 < (T n:ℝ) := Nat.cast_pos.mpr Tpos
  have q : ((b.B n/T n:ℕ):ℝ) ≤ (b.B n:ℝ)/T n :=
    (le_div_iff₀ t).mpr (by exact_mod_cast Nat.div_mul_le_self (b.B n) (T n))
  have m : 2*(b.B n/T n) ≤ Series.P b.A n := by
    exact_mod_cast (show 2*((b.B n/T n:ℕ):ℝ) ≤ Series.P b.A n by linarith only [q,h])
  exact ⟨(Nat.le_div_iff_mul_le Tpos).mpr p,by have := a.pins; omega⟩

lemma word (n : ℕ) : (V n)^4 < 2^(128*h n) := by
  rw [V,←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by have := hpos (n:=n); omega)

theorem memory : ∀ᶠ n in atTop,
    (b.S n:ℝ)*hp b.c n + b.m n*hp b.c n + b.D n*hp b.c n < (V n:ℝ)^4 := by
  have p := Spare.overhead (hp_slow b.c) (by norm_num : (1.2:ℝ)<4)
  filter_upwards [b.sizes,b.side.le,b.headers.le,b.auxiliary.le,
    p (1/4) (by norm_num),upper (Slow.const J 8) b.A] with n g x y z a u
  have v : (8:ℝ)*e b.A n ≤ (V n:ℝ)^4 := u.trans (pow_le_pow_right₀
    (by exact_mod_cast Vpos (n:=n)) (by decide))
  have one := hp_unit (n:=n) (Nat.cast_nonneg (α:=ℝ) b.c)
  have w := (le_mul_of_one_le_right (Nat.cast_nonneg (b.B n)) one).trans z
  have m := (le_mul_of_one_le_right (Nat.cast_nonneg (b.m n)) one).trans x
  rw [←realPower,←realPower,Real.rpow_ofNat] at a
  linarith only [mul_le_mul_of_nonneg_right g.2 (zero_le_one.trans one),a,x,y,w,m,v,
    Nat.cast_pos (α:=ℝ) |>.mpr (epos (A:=b.A) (n:=n))]

end Budget
end AtgCheck.Feedback
