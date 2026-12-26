import AtgCheck.SparsePower

/-! A dyadic choice of the arity, multiplicities, and degree.
The bound is independent of the base alphabet size. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

def depth (k g : ℕ) := 7+4*k+g
def copies (k g : ℕ) := 2*depth k g+3
def shrinkage (k g : ℕ) : ℝ := (1:ℝ)/2^(2*depth k g+1)
def slope (k g : ℕ) : ℝ := 2^k*(1-shrinkage k g)
def beta (k g : ℕ) : ℕ → ℝ
  | 0 => 1
  | s+1 => slope k g * beta k g s + 2*2^k*2^(copies k g)

variable {k g : ℕ}

theorem gain_scale (k g : ℕ) : stepSize k g (2^k) = (2^depth k g : ℝ)⁻¹ := by
  have h : depth k g = 7 + 2*k + k + k + g := by unfold depth; omega
  rw [stepSize,budgetPairs,h]
  push_cast
  simp only [pow_add]
  ring

theorem gain_fraction (k g : ℕ) : stepSize k g (2^k)^2/2 = shrinkage k g := by
  rw [gain_scale,shrinkage,pow_succ _ (2*depth k g),Nat.mul_comm 2 (depth k g),pow_mul,inv_pow]
  ring

theorem fraction_bounds (k g : ℕ) : 0 < shrinkage k g ∧ shrinkage k g ≤ 1/2 := by
  have a := step_bounds k g (show 0<2^k by positivity)
  rw [← gain_fraction]
  exact ⟨by have := a.1;positivity,by nlinarith [a.1,a.2]⟩

theorem large_slope (k2 : 2 ≤ k) : 2 ≤ slope k g := by
  have h : (4:ℝ) ≤ 2^k := by exact le_trans (by norm_num : (4:ℝ)≤2^2) <| pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) k2
  unfold slope
  nlinarith [(fraction_bounds k g).2]

theorem large_beta (k2 : 2 ≤ k) (s : ℕ) : 1 ≤ beta k g s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [beta]
    have a : 0 < (2:ℝ)*2^k*2^copies k g := by positivity
    nlinarith [large_slope (g:=g) k2]

def Sparse (x a : ℕ) (c : ℝ) :=
  ∃ (G A : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : Fintype A),
    Fintype.card G = 2^x ∧ Fintype.card A = 2^a ∧ (∀ b : G, b+b=0) ∧
    ∃ w : Walk G A, Bound w c

theorem sparse (k2 : 2 ≤ k) (gap : Mesh.Gap k g) (r s : ℕ) :
    Sparse (r*(2^k)^s) (r + s*(k+copies k g)) (beta k g s) := by
  induction s with
  | zero =>
    let G := Fin r → ZMod 2
    have bc : ∀ b : G, b+b=0 := by
      intro b
      ext i
      change b i + b i = 0
      rw [← two_mul,show (2:ZMod 2)=0 from by decide,zero_mul]
    have card : Fintype.card G = 2^r := by simp [G,ZMod.card]
    simp only [pow_zero,mul_one,zero_mul,Nat.add_zero,beta]
    exact ⟨G,G,inferInstance,inferInstance,inferInstance,card,card,bc,uniform bc,initial bc⟩
  | succ s ih =>
    obtain ⟨G,A,_,_,_,vx,ax,bit,w,hb⟩ := ih
    let _ : Nonempty A := Fintype.card_pos_iff.mp (by rw [ax]; positivity)
    let I := Fin (2^k)
    have lt : k<2^k := Nat.lt_two_pow_self
    let j : I := ⟨k,lt⟩
    let e : Fin k ↪ I :=
      ⟨fun a => ⟨a.val,a.isLt.trans lt⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val (2^k)) h)⟩
    have hj : j ∉ Set.range e := by
      rintro ⟨a,h⟩
      exact a.isLt.ne (congrArg Fin.val h)
    let n := 2^copies k g - 2
    have eq : n+2 = 2^copies k g :=
      Nat.sub_add_cancel (by
        simpa using Nat.pow_le_pow_right (by decide : 0<2)
          (show 1 ≤ copies k g by unfold copies;omega))
    have c : Fintype.card I = 2^k := Fintype.card_fin _
    have eq' : (n:ℝ)+2 = 2^copies k g := by exact_mod_cast eq
    have sz : 4 ≤ ((n:ℝ)+2)*stepSize k g (Fintype.card I)^2 := by
      rw [eq',c,gain_scale,copies,pow_add,Nat.mul_comm 2 (depth k g),pow_mul,inv_pow]
      field_simp
      nlinarith [sq_nonneg ((2:ℝ)^depth k g)]
    refine ⟨I → G,Key I A n,inferInstance,inferInstance,inferInstance,?_,?_,bin bit,
      power w j n bit,?_⟩
    · rw [Fintype.card_fun,c,vx,← pow_mul,pow_succ,Nat.mul_assoc]
    · simp only [Key,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
        c,eq,ax]
      rw [← pow_add,← pow_add]
      congr 1
      ring
    have h := gain bit gap e hj n sz (by linarith [large_beta (g:=g) k2 s] :
      0≤beta k g s) hb
    rw [c,Nat.cast_pow,Nat.cast_ofNat,gain_fraction,eq'] at h
    rw [beta,slope]
    convert! h using 1

end AtgCheck.Poincare
