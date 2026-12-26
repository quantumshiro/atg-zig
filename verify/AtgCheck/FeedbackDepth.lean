import AtgCheck.FeedbackMainSize

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! The second compression uses the main network as one graph
block. Round its depth upward only after fixing the price gap. -/

lemma ceil_log {x : ℝ} (h : 1 < x) :
    1 ≤ ⌈Real.logb 2 x⌉₊ ∧ x ≤ (2:ℝ)^⌈Real.logb 2 x⌉₊ ∧
      (2:ℝ)^⌈Real.logb 2 x⌉₊ < x*2 := by
  have p := Real.logb_pos (by norm_num : (1:ℝ)<2) h
  refine ⟨Nat.ceil_pos.mpr p,?_,?_⟩
  · rw [←Real.rpow_natCast,←Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans h)]
    exact Nat.le_ceil _
  rw [←Real.rpow_natCast]
  apply (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (Nat.ceil_lt_add_one p.le)).trans_eq
  rw [Real.rpow_add_one (by norm_num),Real.rpow_logb (by norm_num) (by norm_num)
    (zero_lt_one.trans h)]

variable (b : Budget)

def ratio (n : ℕ) := 256*b.C*b.S n / b.limit n
def depth (n : ℕ) := ⌈Real.logb 2 (b.ratio n)⌉₊
def X (n : ℕ) := b.C*b.S n / (2:ℝ)^b.depth n
def z (n : ℕ) := 20*b.E n

lemma Cpos : 0 < b.C := zero_lt_one.trans_le b.size
lemma Xpos (n : ℕ) : 0 < b.X n := by
  have := b.Cpos
  have := b.Spos n
  unfold X
  positivity

namespace Aligned
variable {b : Budget} {n : ℕ} (g : b.Aligned n)
include g

lemma large : 1 < b.ratio n := by
  rw [ratio,lt_div_iff₀ (Nat.cast_pos.mpr (b.lpos n)),one_mul]
  have e : b.limit n < e b.A n := by have := g.sparse; have := g.rails; omega
  have r := (Nat.cast_lt (α:=ℝ)).mpr e
  linarith only [r,b.base n,Nat.cast_nonneg (α:=ℝ) (b.limit n),
    mul_le_mul_of_nonneg_right b.size (Nat.cast_nonneg (b.S n))]

lemma exact : (b.limit n:ℝ)*2^b.r = e b.A n := by exact_mod_cast g.capacity

theorem range : 1 ≤ b.depth n ∧ (b.limit n:ℝ)/512 < b.X n ∧ b.X n ≤ (b.limit n:ℝ)/256 := by
  obtain ⟨p,l,u⟩ := ceil_log g.large
  change b.ratio n ≤ (2:ℝ)^b.depth n at l
  change (2:ℝ)^b.depth n < b.ratio n * 2 at u
  rw [ratio,div_le_iff₀ (Nat.cast_pos.mpr (b.lpos n))] at l
  rw [ratio,div_mul_eq_mul_div,lt_div_iff₀ (Nat.cast_pos.mpr (b.lpos n))] at u
  rw [X]
  refine ⟨p,(lt_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩ <;>
    linarith only [l,u]

end Aligned

theorem depths : ∀ᶠ n in atTop, 1 ≤ b.depth n ∧ (b.depth n:ℝ) ≤ b.a*n := by
  have shrinks := relative b.A (u:=2*b.ε) (v:=b.a) (by linarith only [b.pos,b.spare])
  filter_upwards [b.eventual,b.main,(shrinks.const
    (show 0 < 1024*b.C*2^b.r by have := b.Cpos; positivity)).le] with n h g k
  refine ⟨h.range.1,?_⟩
  have x := mul_le_mul_of_nonneg_left g (show 0 ≤ 512*b.C*2^b.r by
    have := b.Cpos; positivity)
  change _ ≤ (e b.A n:ℝ)*hp b.a n at k
  rw [←h.exact] at k
  have w : b.ratio n * 2 ≤ hp b.a n := by
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (b.lpos n))]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^b.r)
    linarith only [x,k]
  have u : (2:ℝ)^b.depth n ≤ (2:ℝ)^(b.a*n) := (ceil_log h.large).2.2.le.trans w
  rw [←Real.rpow_natCast] at u
  exact le_of_not_gt fun h' => u.not_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h')

end Budget
end AtgCheck.Feedback
