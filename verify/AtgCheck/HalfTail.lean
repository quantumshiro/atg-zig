import AtgCheck.HalfSchedule
import AtgCheck.LoadTail

/-! The correction charges in one round, with a separate budget for
each class at each substitution. Positions and occurrences can repeat
in the lists of contributors. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {W L I K : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype K]
  {d : ℕ} {w : W → L → Fin d → ℝ} {l : W → L → ℝ}
  {f : I → ℝ} {j : I → K → W × L} {a b : ℝ}

lemma at_threshold (u : Uses j b) (t : Local j a m (Function.uncurry l) f)
    (ha : 0≤a) (hm : m≤C*R*x) (hc : 0≤C*R*x)
    (h₁ : a*(1+Fintype.card K)≤A) (h₂ : a^2*Fintype.card K*b≤A^2) :
    (∑ i, excess (f i) (A*C*R*x)^2) ≤ A^2*(∑ v, ∑ s, excess (l v s) (C*R*x)^2) := by
  have step := Dose.tail u t ha hm
  rw [Fintype.sum_prod_type] at step
  refine le_trans ?_ (step.trans (mul_le_mul_of_nonneg_right h₂
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (le_max_right ..) _ 2
  unfold excess
  apply max_le_max _ le_rfl
  linarith only [mul_le_mul_of_nonneg_right h₁ hc]

theorem Parameters.square_cost (p : Parameters r A B C D R)
    (rep : Estimates n R D x C z l w) (hn : 0≤n) (hx : 0≤x) (hm : m≤x)
    (u : Uses j b) (t : Local j a m (Function.uncurry l) f) (hf : ∀ i, 0≤f i)
    (ha : 0≤a)
    (h₁ : a*(1+Fintype.card K)≤A) (h₂ : a^2*Fintype.card K*b≤A^2) :
    (Repack.size W L:ℝ)*∑ i, (f i)^2 ≤ B*((n*x)*(∑ i, f i) + D^2*(n*x)^2/R) := by
  obtain ⟨hA,hC,_,_,cr,hr,_⟩ := p.positive
  have low := one_le_mul_of_one_le_of_one_le p.structural (p.structural.trans cr)
  have e : m≤C*R*x := hm.trans (le_mul_of_one_le_left hx low)
  apply squares f hf hA.le hC.le hn hx hr (by positivity) rep.upper _ p.coefficients p.tail
  rw [mul_assoc (A^2),mul_assoc (A^2)]
  exact (at_threshold u t ha e (by positivity) h₁ h₂).trans
    (mul_le_mul_of_nonneg_left rep.tail (sq_nonneg A))

namespace Binary
variable (c a q : ℕ)

theorem combined {S : Type} [Fintype S] (hi lo : S → ℝ) (hX : 0≤X)
    (bound : (Fintype.card S:ℝ) ≤ power q)
    (high : ∀ i, hi i ≤ cutoff c a q * X) (low : ∀ i, lo i ≤ cutoff c a q * X)
    (count : F ≤ ∑ i, (hi i+lo i)) :
    512*(power a)^2*power (loss c a)*F ≤ X := by
  have t := sum_le_sum (s:=univ) (fun i _ => add_le_add (high i) (low i))
  rw [sum_const,card_univ,nsmul_eq_mul] at t
  have hn : 0≤cutoff c a q := inv_nonneg.mpr (zero_le_one.trans (one _))
  have p := (count.trans t).trans (mul_le_mul_of_nonneg_right bound (by positivity))
  have hb : 0≤power (loss c a) := zero_le_one.trans (one _)
  linarith only [mul_le_mul_of_nonneg_left p
    (show 0≤512*(power a)^2*power (loss c a) by positivity),congrArg (· * X) (limit c a q)]

end Binary
end AtgCheck.Halving
