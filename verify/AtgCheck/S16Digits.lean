import AtgCheck.S16Cutoff
import Mathlib.Algebra.Order.Round

/-! Common-radix substitution. Each real coordinate uses signed
binary digits and nearest-even rounding, as in Rational.roundBinary. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset
open scoped Classical ComplexConjugate
variable {D E : ℕ} {M N : ℝ} {f g : ℂ → ℂ}

namespace Radix

def nearest (x : ℝ) : ℤ := if x = round x - (1/2:ℝ) ∧ round x % 2 = 1 then round x - 1 else round x

theorem half (x : ℝ) : |x - nearest x| ≤ 1/2 := by
  rw [nearest]
  split
  · rename_i h
    push_cast
    rw [abs_le]
    constructor <;> linarith [h.1]
  exact abs_sub_round x

theorem even (x : ℝ) (h : |x - nearest x| = 1/2) : nearest x % 2 = 0 := by
  unfold nearest at *
  split at *
  · rename_i ht
    rw [if_pos ht,Int.sub_emod,ht.2]
    norm_num
  rename_i hn
  rw [if_neg hn]
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1/2) |>.mp h with a|a
  · linarith [sub_half_lt_round x]
  have := mt (fun p => And.intro (by linarith : x = round x - (1/2:ℝ)) p) hn
  omega

theorem unsigned (k x : ℕ) (hx : x < 2^k) :
    ∃ d : Fin k → ℕ, (∀ i, d i ≤ 1) ∧ ∑ i, d i * 2^i.val = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    exact ⟨Fin.elim0,(fun i => Fin.elim0 i),by simp;omega⟩
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨d,hd,eq⟩ := ih (x/2) (by omega)
    refine ⟨Fin.cons (x%2) d,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp;omega
      | succ i => simpa using hd i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero,pow_zero,mul_one,Fin.cons_succ, Fin.val_succ,pow_succ,
      ←mul_assoc,←Finset.sum_mul,eq]
    omega

theorem signed (k : ℕ) (x : ℤ) (hx : x.natAbs < 2^k) :
    ∃ d : Fin k → ℤ, (∀ i, ‖(d i:ℂ)‖ ≤ 1) ∧ ∑ i, (d i:ℂ) * 2^i.val = x := by
  obtain ⟨d,hd,eq⟩ := unsigned k x.natAbs hx
  refine ⟨fun i => x.sign * d i,?_,?_⟩
  · intro i
    have bound : (x.sign*(d i:ℤ)).natAbs ≤ 1 := by
      rw [Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
      split <;> simp [hd]
    rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast bound
  have e : ∑ i, ((d i:ℕ):ℂ) * 2^i.val = x.natAbs := by exact_mod_cast eq
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, ←Finset.mul_sum,e]
  simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℂ)) (Int.sign_mul_natAbs x)

def unit (s : ℕ) := (2:ℝ)^(-(s:ℤ))

theorem positive (s : ℕ) : 0 < unit s := by unfold unit; exact zpow_pos (by norm_num) _

theorem small (s : ℕ) : unit s ≤ 1 := by
  simpa [unit] using zpow_le_zpow_right₀ (a:=(2:ℝ)) (m:=-(s:ℤ)) (n:=0) (by norm_num) (by omega)

theorem real_digits (s : ℕ) (x : ℝ) (hx : |x| ≤ 2^s) :
    ∃ f : ℂ → ℂ, Digital s (2*s+1) f ∧ ‖(x:ℂ)-f 2‖ ≤ unit s / 2 := by
  let y := nearest (x*2^s)
  have bound : y.natAbs < 2^(2*s+1) := by
    have h : |(y:ℝ)| < (2:ℝ)^(2*s+1) := by
      have n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*s)
      have e : |x*2^s| ≤ (2:ℝ)^(2*s) := by
        rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^s),two_mul,pow_add]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      have a : |x*2^s-y| ≤ 1/2 := half _
      rw [pow_succ]
      have t : |(y:ℝ)| ≤ |x*2^s| + |x*2^s-y| := by
        rw [abs_sub_comm]
        simpa using (abs_add_le (x*2^s) (y-x*2^s))
      linarith
    rw [←Int.cast_abs,←Nat.cast_natAbs] at h
    exact_mod_cast h
  obtain ⟨d,hd,eq⟩ := signed _ y bound
  let f (z : ℂ) := ∑ i, (d i:ℂ) * z ^ ((i.val:ℤ)-s)
  refine ⟨f,?_,?_⟩
  · have e := Digital.sum univ (fun _ => (1:ℝ))
      (fun i z => (d i:ℂ) * z ^ ((i.val:ℤ)-s))
      (fun i _ => Digital.digit (D:=s) (by constructor <;> omega) (Gaussian.int (d i)) (hd i))
    simpa [f] using e
  have at_two : f 2 = (y:ℂ) / 2^s := by
    unfold f
    simp_rw [zpow_sub₀ (by norm_num : (2:ℂ) ≠ 0),zpow_natCast,←mul_div_assoc,←Finset.sum_div,eq]
  rw [at_two, show (x:ℂ)-(y:ℂ)/2^s = (((x*2^s-y:ℝ)/2^s:ℝ):ℂ) by
    push_cast;field_simp,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^s)]
  exact (div_le_div_of_nonneg_right (half _) (by positivity : 0 ≤ (2:ℝ)^s)).trans_eq
    (by rw [unit,zpow_neg,zpow_natCast];ring)

def mass (s : ℕ) := 2 * (2*(s:ℝ)+1)
theorem mass_one (s : ℕ) : 1 ≤ mass s := by unfold mass; linarith [Nat.cast_nonneg (α:=ℝ) s]

theorem complex_digits (s : ℕ) (x : ℂ) (hx : ‖x‖ ≤ 2^s) :
    ∃ f : ℂ → ℂ, Digital s (mass s) f ∧ ‖x-f 2‖ ≤ unit s := by
  obtain ⟨r,hr,er⟩ := real_digits s x.re ((Complex.abs_re_le_norm x).trans hx)
  obtain ⟨i,hi,ei⟩ := real_digits s x.im ((Complex.abs_im_le_norm x).trans hx)
  refine ⟨fun z => r z + i z * Complex.I,?_,?_⟩
  · have d : Digital 0 1 (fun _ => Complex.I) :=
      Digital.constant ⟨0,1,by simp⟩ (by simp)
    have u := hi.mul d
    rw [Nat.add_zero,mul_one] at u
    simpa [mass,two_mul] using hr.add u
  rw [show x-(r 2 + i 2 * Complex.I) = (x.re-r 2) + (x.im-i 2)*Complex.I by
    linear_combination -(Complex.re_add_im x)]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add er ei).trans_eq (by ring)

end Radix
end AtgCheck.Transfer
