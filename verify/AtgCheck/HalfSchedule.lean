import AtgCheck.HalfRound

/-! A symbolic parameter choice. We store the exponents of D, R and the
reciprocal cutoff. No field or graph of these sizes is allocated. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}

namespace Binary
variable (c a q : ℕ)

def power (i : ℕ) : ℝ := 2^i
def blocks := c+3
def loss := 2*a+2*c+2
def spread := 1+a+c
def lanes := 9+2*a+loss c a+2*spread c a
def precision := 10+2*a+loss c a+q
def cutoff := (power (precision c a q))⁻¹

lemma one (j) : 1≤power j := one_le_pow₀ (by norm_num)

lemma calibrated :
    power (loss c a) = 4*(power a)^2*(power c)^2 ∧
    power (spread c a) = 2*power a*power c ∧
    power (lanes c a) = 512*(power a)^2*power (loss c a)*(power (spread c a))^2 ∧
    power (precision c a q) = 1024*(power a)^2*power (loss c a)*power q := by
  simp only [lanes,precision,loss,spread,power,two_mul (α:=ℕ),pow_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma geometric : 8*(1/2:ℝ)^blocks c*power c = 1 := by
  rw [blocks,power,one_div,inv_pow,pow_add]
  field_simp
  norm_num

theorem schedule : Parameters (blocks c) (power a) (power (loss c a))
    (power c) (power (spread c a)) (power (lanes c a)) := by
  obtain ⟨bl,d,r,_⟩ := calibrated c a 0
  have ha := one a
  have hc := one c
  have a2 : 1≤(power a)^2 := one_le_pow₀ ha
  have ac := one_le_mul_of_one_le_of_one_le ha hc
  have ab := one_le_mul_of_one_le_of_one_le a2 (one (loss c a))
  have e : 1≤power (spread c a) := one _
  have u : (1+2*power a)*power c ≤ 3*power a*power c := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have v := mul_le_mul_of_nonneg_right ab (sq_nonneg (power (spread c a)))
  have h := mul_le_mul_of_nonneg_right
    (show 2*power a≤4*power a^2 by nlinarith) (sq_nonneg (power c))
  refine ⟨ha,hc,by linarith only [bl,h],?_,(geometric c).le,d.ge,?_,r.ge⟩
  · linarith only [bl,mul_nonneg (sq_nonneg (power a)) (sq_nonneg (power c))]
  · linarith only [r,v,u,d,e,show power (spread c a) ≤ (power (spread c a))^2 by nlinarith]

lemma limit : 512*(power a)^2*power (loss c a)*(2*power q*cutoff c a q) = 1 := by
  have ha : 0<power a := lt_of_lt_of_le zero_lt_one (one a)
  have hb : 0<power (loss c a) := lt_of_lt_of_le zero_lt_one (one _)
  have hq : 0<power q := lt_of_lt_of_le zero_lt_one (one _)
  rw [cutoff,(calibrated c a q).2.2.2]
  field_simp
  ring

end Binary
end AtgCheck.Halving
