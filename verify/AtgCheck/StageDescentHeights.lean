import AtgCheck.StageDescentScales

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Uniform bounds for every layer of the schedule. The ratio condition
13 ≤ κ w is achieved by choosing the dyadic routing scale sufficiently small. -/

def width (κ : ℝ) (g : ℕ) := ⌈(g:ℝ)^(1+κ)⌉₊
def R (κ : ℝ) (g : ℕ) := 2^g * width κ g

structure Ready (A w b n : ℕ) : Prop where
  pos : 0 < w
  big : 2*2^w*(b+1) ≤ n^2
  early : n*(A+10) ≤ h n

theorem ready (A w b : ℕ) (hw : 0 < w) : ∀ᶠ n in atTop, Ready A w b n := by
  filter_upwards [before (A+10), eventually_ge_atTop (2*2^w*(b+1))] with n he hg
  exact ⟨hw,hg.trans (by nlinarith),he⟩

namespace Ready
variable {A w b n : ℕ} {κ : ℝ} (r : Ready A w b n)

def schedule : Schedule where
  h := h n
  start := h n - n*(A+10)
  w := w
  b := b
  cut := n^2
  pos := r.pos
  bounded := Nat.sub_le _ _
  large := r.big

theorem length : w*(r.schedule.J-1) ≤ n := by
  have k := r.schedule.length
  change w*(r.schedule.J-1) ≤ Nat.log 2 (2^n) at k
  rwa [Nat.log_pow (by decide)] at k

theorem count : r.schedule.J ≤ n+1 := by
  have p := (Nat.le_mul_of_pos_left _ r.pos).trans r.length
  omega

theorem losses {E : ℕ} (large : V n ≤ 128*E) : r.schedule.J ≤ 248*E := by
  have i : n < h n := Nat.lt_two_pow_self
  have j : h n < V n := Nat.lt_two_pow_self
  have := r.count
  omega

lemma span {i : ℕ} (hi : i ≤ r.schedule.J) : w*i ≤ n+w := by
  have h1 : i ≤ r.schedule.J-1+1 := by omega
  have h2 := Nat.mul_le_mul_left w h1
  rw [Nat.mul_succ] at h2
  exact h2.trans (Nat.add_le_add_right r.length w)

theorem growth (hκ : 0 ≤ κ) (hw : 13 ≤ κ*w) {i : ℕ} (hi : i ≤ r.schedule.J) :
    (8192:ℝ)^i ≤ 8192 * hp κ n := by
  have h1 : (w:ℝ)*(i:ℝ) ≤ n+w := by exact_mod_cast r.span hi
  have h3 : (13:ℝ)*i ≤ 13 + κ*n := by
    by_cases he : i = 0
    · rw [he]
      push_cast
      nlinarith [mul_nonneg hκ (Nat.cast_nonneg n)]
    have h4 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    nlinarith only [mul_le_mul_of_nonneg_left h1 hκ,
      mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h4)]
  rw [show (8192:ℝ) = 2^(13:ℝ) by norm_num,hp,power]
  rw [← Real.rpow_mul_natCast (by norm_num), ←Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h3

lemma first : 2^r.schedule.start * (h n)^10 = P A n := by
  have := r.early
  rw [show r.schedule.start = h n - n*(A+10) by rfl, ← Hpow, H, ← pow_add, P]
  congr 1
  rw [Nat.mul_add] at *
  omega

theorem call (hκ : κ ≤ 1) {i : ℕ} (hi : i < r.schedule.J) :
    T n * R κ (r.schedule.g i) * (h n)^8 ≤ e A n := by
  let s := r.schedule
  have g0 : 0 < s.g i := s.cut_pos.trans_le (s.running hi)
  have g1 : s.g i ≤ s.start := s.decreasing (Nat.zero_le _)
  have g2 := g1.trans s.bounded
  have hw : width κ (s.g i) ≤ (h n)^2 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    have l : (1:ℝ) ≤ s.g i := by exact_mod_cast g0
    apply (Real.rpow_le_rpow_of_exponent_le l (show 1+κ ≤ (2:ℝ) by linarith)).trans
    rw [Real.rpow_two]
    exact_mod_cast Nat.pow_le_pow_left g2 2
  calc
    _ ≤ T n * (2^s.start * (h n)^2) * (h n)^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) g1) hw))
    _ = e A n := by
      rw [mul_assoc,mul_assoc,← pow_add,r.first]
      rfl

end Ready
end Series
end AtgCheck.StageDescent
