import AtgCheck.SparseFamily

/-! Explicit sufficiency of the recursion depth. No asymptotic
choice of the depth or of any of the padding sizes is needed. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

def levelBits (k g : ℕ) := 2*depth k g+1+(k+copies k g+2)+14
def levels (k g : ℕ) := 2^levelBits k g
def lengthBits (k s : ℕ) := k*s-2
def leafBits (k g s : ℕ) := 2+s*(2*k+copies k g)
def portBits (k g s : ℕ) := leafBits k g s*(2^k)^s
def insideBits (k g s : ℕ) := leafBits k g s+s*(k+copies k g)
def startCost (k g : ℕ) : ℝ := 2^(k+copies k g+2)

variable {k g s : ℕ}

theorem beta_scale (k2 : 2 ≤ k) (g s : ℕ) :
    beta k g s + 2*2^k*2^copies k g ≤ startCost k g * (slope k g)^s := by
  have big : 1 ≤ (2:ℝ)^k*2^copies k g := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  induction s with
  | zero =>
    rw [beta,pow_zero,startCost,pow_add,pow_add]
    linarith
  | succ s ih =>
    rw [beta,pow_succ,← mul_assoc]
    have h := large_slope (g:=g) k2
    have h' := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ slope k g)
    linarith [mul_le_mul_of_nonneg_right h (le_trans zero_le_one big)]

theorem beta_budget (k g : ℕ) :
    (16384:ℝ)*startCost k g*(1-shrinkage k g)^levels k g ≤ 1 := by
  let t := shrinkage k g
  obtain ⟨hp,hq⟩ : 0<t ∧ t≤1/2 := fraction_bounds k g
  have scale : 16384*startCost k g = (levels k g:ℝ)*t := by
    unfold t levels levelBits startCost shrinkage
    push_cast
    rw [pow_add,pow_add]
    field_simp
    ring
  rw [scale]
  have h : 0≤1-t := by linarith
  calc
    _ ≤ (1+t)^levels k g * (1-t)^levels k g :=
      mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith : -2 ≤ t) _))
        (pow_nonneg h _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith)

theorem level_bound (k2 : 2 ≤ k) (g : ℕ) :
    3 ≤ k*levels k g := by
  have h : 2 ≤ levels k g := by
    simpa [levels] using Nat.pow_le_pow_right (by decide : 0<2)
      (show 1 ≤ levelBits k g by unfold levelBits;omega)
  exact (by decide : 3≤2*2).trans (Nat.mul_le_mul k2 h)

theorem length_card (h : 3 ≤ k*s) : (2^k)^s = 4*2^lengthBits k s := by
  rw [← pow_mul,← show 2^2=4 by decide,← pow_add]
  congr 1
  unfold lengthBits
  omega

theorem small_beta (k2 : 2 ≤ k) (g : ℕ) :
    3456 * beta k g (levels k g) ≤ (2:ℝ)^lengthBits k (levels k g) := by
  let n := levels k g
  have h := beta_scale k2 g n
  have s : (2^k:ℝ)^n = 4*2^lengthBits k n := by exact_mod_cast length_card (level_bound k2 g)
  rw [slope,mul_pow,s] at h
  have c := mul_le_mul_of_nonneg_right (beta_budget k g) (show (0:ℝ) ≤ 2^lengthBits k n by positivity)
  change 3456*beta k g n ≤ (2:ℝ)^lengthBits k n
  change 16384*startCost k g*(1-shrinkage k g)^n*(2:ℝ)^lengthBits k n ≤ _ at c
  linarith [large_beta (g:=g) k2 n,show 0 < (2:ℝ)^k*2^copies k g by positivity]

theorem space (h : 3 ≤ k*s) (g : ℕ) :
    lengthBits k s + (insideBits k g s+2)*2^lengthBits k s ≤ portBits k g s := by
  have a : lengthBits k s + (insideBits k g s+2) ≤ leafBits k g s*4 := by
    unfold lengthBits insideBits leafBits
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm s 2,Nat.mul_comm s k]
    omega
  rw [portBits,length_card h,← Nat.mul_assoc]
  have b := Nat.mul_le_mul_right (2^lengthBits k s) a
  rw [Nat.add_mul] at b
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity : 0<2^lengthBits k s)) _).trans b

end AtgCheck.Poincare
