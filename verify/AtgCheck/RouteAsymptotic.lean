import AtgCheck.RouteGrowth

/-! Proof of the sufficiently-large-scale quantifier in Lemma
17.1. The powers governing the split and its error are fixed before
taking the asymptotic limit. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank AtgCheck.Transfer.Growth Asymptotics

namespace Series
variable {L : Scale} {D : ℕ → Sample} {M : ℝ}

lemma Control.split (h : Control L ε D) (a e p : ℕ) (pos : 0 < c) :
    ∀ᶠ i in atTop, loss (D i).J (L i) a e p ≤ c * (D i).nD := by
  let k : ℝ := (2*p+3/2*radices a e)
  have hp : 0 < k := by unfold k radices;positivity
  have den : 0 < 2*k := by positivity
  filter_upwards [L.large 3,h.scarcity.bound (div_pos pos den)] with i big y
  have log := log_lower big
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (D i).nD_bounds.1] at y
  have l := (le_abs_self _).trans y
  rw [div_mul_eq_mul_div,le_div_iff₀ den] at l
  change (((D i).m:ℝ)+2) * (k * Real.logb 2 (L.n i)) ≤ _
  calc
    _ ≤ (2*(1+(D i).m)) * (k*Real.logb 2 (L.n i)) :=
      mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) (D i).m])
        (mul_nonneg hp.le (by linarith))
    _ = (1+((D i).m:ℝ))*Real.logb 2 (L.n i)*(2*k) := by ring
    _ ≤ _ := l

def Both (D : Sample) (M s : ℝ) :=
  D.format.Two D.A D.labels M s ∧ D.input.Rules false ∧ D.input.Bounds s D.H

def Alone (D : Sample) (c s : ℝ) :=
  D.format.One D.A D.labels c s ∧ D.input.Rules true ∧ D.input.Bounds s D.H

def Certified (D : Sample) (s : ℝ) := D.input.Certified s D.H

/-- General two-phase version, with the constant c = 1/(10000M). -/
theorem two_phase (hM : 1 ≤ M) (h : Control L ε D)
    (valid : ∀ᶠ i in atTop, Both (D i) M (level L ε i)) :
    ∀ᶠ i in atTop, Certified (D i) (level L ε i) := by
  obtain ⟨a,e,p,reg⟩ := h.growth
  have pos := (constants hM).2.2.2.1
  have lim := tending (L:=L) h.exponent
  filter_upwards [lim.eventually_ge_atTop 3,lim.eventually_ge_atTop (fraction M)⁻¹,
    reg,valid,h.split a e p pos] with i hs big growth ok loss
  exact (D i).input.two_phase hs hM ((inv_le_iff_one_le_mul₀' pos).mp big)
    ok.1 ok.2.1 ok.2.2 growth loss

/-- In phase B alone the permitted shortfall is any fixed c < 1. -/
theorem one_phase (hc : c < 1) (h : Control L ε D)
    (valid : ∀ᶠ i in atTop, Alone (D i) c (level L ε i)) :
    ∀ᶠ i in atTop, Certified (D i) (level L ε i) := by
  obtain ⟨a,e,p,reg⟩ := h.growth
  have pos : 0 < fractionB c := div_pos (by linarith) (by norm_num)
  have lim := tending (L:=L) h.exponent
  filter_upwards [lim.eventually_ge_atTop 3,lim.eventually_ge_atTop (fractionB c)⁻¹,
    reg,valid,h.split a e p pos] with i hs big growth ok loss
  exact (D i).input.one_phase hs ((inv_le_iff_one_le_mul₀' pos).mp big)
    ok.1 ok.2.1 ok.2.2 growth loss

end Series
end AtgCheck.Route
