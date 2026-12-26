import AtgCheck.Blades
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Bit costs of the adjacent exterior powers. The degree is chosen by
rounding toward the middle of Pascal's row, as in movement.Split.init. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
variable {p d : ℕ} {c : ℝ}

structure Degree (p : ℕ) (c : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  lt : d < p
  up : bits (Blade p (d+1)) ≤ bits (Blade p d) + c + 1
  down : bits (Blade p (d-1)) ≤ bits (Blade p d) - c + 1

lemma blade_bits (p d : ℕ) :
    bits (Blade p d) = Real.logb 2 (p.choose d) := by rw [bits_eq,blade_count]

lemma from_ratios (hu : 0 < d) (hd : d < p)
    (up : (p:ℝ) - d ≤ 2^c * (d+1))
    (down : 2^c * d ≤ 2 * ((p:ℝ) - d + 1)) : Degree p c d := by
  have n₀ : (0:ℝ) ≤ p.choose d := Nat.cast_nonneg _
  have nn : (0:ℝ) < p := Nat.cast_pos.mpr (lt_trans hu hd)
  have h : (d:ℝ) < p := by exact_mod_cast hd
  have pos := blade_ne hd.le
  have two : (0:ℝ) < 2 := by norm_num
  have bottom : (0:ℝ) < 2^c := by positivity
  refine ⟨hu,hd,?_,?_⟩
  · have h₁ : Nonempty (Blade p (d+1)) := blade_ne hd
    have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq p d)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd.le] at eq
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    rw [bits_le_iff,Real.rpow_add two,rpow_bits,blade_count,blade_count]
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<d+1)).mp
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left up n₀
  have h₂ : Nonempty (Blade p (d-1)) := blade_ne (by omega)
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq p (d-1))
  rw [Nat.sub_add_cancel hu,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : d-1 ≤ p),
    Nat.cast_sub hu,Nat.cast_one] at eq
  rw [bits_le_iff,Real.rpow_add two,Real.rpow_one,Real.rpow_sub two,rpow_bits,
    blade_count,blade_count,div_mul_eq_mul_div,le_div_iff₀ bottom]
  apply (mul_le_mul_iff_left₀ (by linarith : (0:ℝ) < (p:ℝ) - d + 1)).mp
  calc
    _ = (p.choose d : ℝ) * (2 ^ c * d) := by
      linear_combination - (2^c) * eq
    _ ≤ _ := by rw [mul_assoc (p.choose d : ℝ) 2]; exact mul_le_mul_of_nonneg_left down n₀

def degree (p : ℕ) (c : ℝ) : ℕ :=
  let d := ⌈(p:ℝ) / (1 + 2 ^ |c|)⌉₊
  if c < 0 then p - d else d

lemma positive_degree (hp : 2 ≤ p) (hc : 0 ≤ c) (bound : 2^c ≤ (p:ℝ)) :
    Degree p c ⌈(p:ℝ)/(1+2^c)⌉₊ := by
  let d := ⌈(p:ℝ)/(1+2^c)⌉₊
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have one : (1:ℝ) ≤ 2^c := Real.one_le_rpow (by norm_num) hc
  have den : (0:ℝ) < 1+2^c := by positivity
  have hp' : (0:ℝ)<p := by linarith
  have up : (p:ℝ) ≤ d * (1+2^c) := (div_le_iff₀ den).mp (Nat.le_ceil _)
  have lo : ((d:ℝ)-1)*(1+2^c) < p :=
    (lt_div_iff₀ den).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
  have hd : d ≤ p-1 := Nat.ceil_le.mpr <| (div_le_iff₀ den).mpr (by
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    nlinarith)
  have pos : 0 < d := Nat.ceil_pos.mpr (by positivity)
  change Degree p c d
  refine from_ratios pos (by omega) (by nlinarith) ?_
  by_cases e : d = 1
  · rw [e,Nat.cast_one]
    linarith
  have h : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  nlinarith


lemma complement_bits (h : d ≤ p) :
    bits (Blade p (p-d)) = bits (Blade p d) := by
  rw [blade_bits,blade_bits,Nat.choose_symm h]

lemma Degree.flip (h : Degree p (-c) d) : Degree p c (p - d) := by
  obtain ⟨pos,lt,up,down⟩ := h
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show p-d+1 = p-(d-1) by omega,complement_bits (by omega : d-1 ≤ p),
      complement_bits lt.le]
    simpa [sub_neg_eq_add] using down
  rw [show p-d-1 = p-(d+1) by omega,complement_bits (by omega : d+1 ≤ p),
    complement_bits lt.le]
  simpa [sub_eq_add_neg] using up

theorem choose_degree {h : ℕ} (hh : 0 < h) (hc : |c| ≤ h) :
    Degree (2^h) c (degree (2^h) c) := by
  have hp : 2 ≤ 2^h := le_self_pow₀ (by norm_num) hh.ne'
  have bound := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc
  rw [Real.rpow_natCast] at bound
  have r := positive_degree hp (abs_nonneg c) (by simpa using bound)
  unfold degree
  split
  · rename_i hneg
    apply Degree.flip
    rw [abs_of_neg hneg] at r ⊢
    exact r
  rename_i hpos
  rw [abs_of_nonneg (not_lt.mp hpos)] at r ⊢
  exact r

end AtgCheck.Motion
