import AtgCheck.ProbeDyadic

/-! Finite analytic inequalities for every sufficiently large W. The path and chain margins are explicit, and the sampler, geometric tolerance and numerical precision can be chosen independently. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Dyadic
variable {W : ℕ} {p : ℝ} {P : Params}

structure Chosen (k W : ℕ) (p : ℝ) (P : Params) : Prop where
  large : Large k W p
  scale : P.t = step W
  power : P.W = W
  padding : P.p₀ = p
  initial : P.c * P.base k (stages W) ≤ P.α

namespace Chosen
variable (h : Chosen k W p P)
include h

lemma step_le_one : P.T ≤ 1 := by
  rw [Params.T,h.scale]
  exact pow_le_one₀ (step_pos _).le (step_le _)

lemma alpha : 2*P.α ≤ P.β := by
  have n := P.exponent
  have e : 10+2*k ≤ P.W := h.power.symm ▸ h.large.many
  unfold Params.α Params.β
  field_simp
  nlinarith [show 0 ≤ (k:ℝ) from Nat.cast_nonneg _]

lemma small : P.Control k (stages W) := by
  refine ⟨h.initial,?_,h.alpha⟩
  have m : 10+2*k ≤ P.W := h.power.symm ▸ h.large.many
  have a := pow_le_one₀ P.T_pos.le h.step_le_one (n:=4)
  have b := pow_le_one₀ P.T_pos.le h.step_le_one (n:=2)
  have n := P.exponent
  unfold Params.α Params.β
  field_simp
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg k : (0:ℝ) ≤ k) b]

lemma expense :
    64*k*stages W*P.fee*P.W^4 ≤ 1 := by
  rw [Params.fee,h.scale,h.padding,h.power,fee_eq]
  have t := mul_le_mul_of_nonneg_left (stages_price W)
    (show 0 ≤ 64*k*((W:ℝ)^4*(rate p)^W) from by
      have : 0 ≤ rate p := Real.rpow_nonneg (by norm_num) _
      positivity)
  linarith only [t,h.large.cheap]

variable [NeZero k]

lemma cost : 2*P.fee ≤ P.α/(32*k*stages W) := by
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have d : 0 < (stages W:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have n := P.exponent
  unfold Params.α
  field_simp
  linarith only [h.expense]

lemma install : (1+2*k)*stages W*P.fee ≤ 1 := by
  have m : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have n : 1 ≤ P.W := by rw [h.power]; linarith [h.large.many]
  have w : 1+2*k ≤ 64*k*P.W^4 := by
    nlinarith [one_le_pow₀ n (n:=4)]
  have a := mul_le_mul_of_nonneg_right w
    (mul_nonneg (Nat.cast_nonneg (stages W)) P.fee_pos.le)
  linarith only [a,h.expense]

omit h in
lemma estimate_tol (P : Params) (k : ℕ) [NeZero k] :
    P.tol k ≤ P.T ∧ √(2*(k:ℝ))*P.tol k ≤ P.T := by
  have m : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have d : 0 < (k:ℝ) := by linarith
  have a : √(2*(k:ℝ)) ≤ 100*k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  unfold Params.tol
  exact ⟨(div_le_self P.T_pos.le (by linarith)),(mul_le_mul_of_nonneg_right a
    (div_nonneg P.T_pos.le (by positivity))).trans_eq (by field_simp)⟩

lemma low : P.gait k (stages W) ≤ 1/2 := by
  obtain ⟨a,b⟩ := estimate_tol P k
  have c : (stages W:ℝ)*P.T ≤ 18*step W := by
    rw [Params.T,h.scale]
    linarith only [mul_le_mul_of_nonneg_right (stages_price W) (step_pos W).le]
  have t : P.T ≤ step W := by
    rw [Params.T,h.scale,sq]
    exact mul_le_of_le_one_right (step_pos _).le (step_le _)
  unfold Params.gait
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (stages W)),h.large.short]

lemma enough : 1 + P.tol k < (length k W : ℝ)*(P.threshold k-P.tol k) := by
  have m : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have d : 0 < (k:ℝ) := by linarith
  have s : √(k:ℝ) ≤ k := by
    apply le_of_sq_le_sq _ d.le
    rw [Real.sq_sqrt d.le]
    nlinarith
  have lo : P.T/(4*k) ≤ P.threshold k := by
    exact div_le_div_of_nonneg_left P.T_pos.le
      (by have := Real.sqrt_pos.mpr d; positivity) (mul_le_mul_of_nonneg_left s (by norm_num))
  have e : (length k W:ℝ)*P.T = 32*k := by rw [Params.T,h.scale,length_eq]
  have g : (length k W:ℝ)*(P.T/(4*k)-P.tol k) = 8-32/100 := by
    rw [Params.tol,mul_sub,← mul_div_assoc,← mul_div_assoc,e]
    field_simp
    ring
  have a := (estimate_tol P k).1.trans h.step_le_one
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (length k W))]

theorem budget : P.Budget k (stages W) (length k W) := by
  refine ⟨h.small,h.low,?_,h.enough,h.cost,h.install⟩
  exact pos_of_mul_pos_right
    ((add_pos zero_lt_one (P.tol_pos k)).trans h.enough) (Nat.cast_nonneg _)

end Chosen
end Dyadic

end AtgCheck.Probe
