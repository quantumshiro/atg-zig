import AtgCheck.RouteAsymptotic
import AtgCheck.S16Gap

/-! The simultaneous quantifiers of Definition 16.1. Degree,
logarithmic coefficient height, and reciprocal gap are polynomial.
The variables retain the norm envelope of the unfactored matrices. -/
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

def savings (L : Scale) (ε : ℝ) (i : ℕ) := gain (level L ε i)

lemma gap_positive (h : 0 < ε) : PositiveGap L (savings L ε) := by
  obtain ⟨d,p⟩ := (polynomial L ε).pow 52
  refine ⟨d,?_⟩
  filter_upwards [p,(tending (L:=L) h).eventually_ge_atTop 1] with i hi large
  have hs : 0 < level L ε i := zero_lt_one.trans_le large
  rw [savings,gain,le_mul_inv_iff₀ (by positivity),one_mul]
  exact (le_abs_self _).trans hi

lemma gap_tends (h : 0 < ε) : Tendsto (savings L ε) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 52 ≠ 0)).comp (tending (L:=L) h)).inv_tendsto_atTop

def parameters (L : Scale) (D : ℕ → Sample) :=
  ∃ d, Envelope L (some d) (fun i => (D i).H)

structure Conclusion (L : Scale) (ε : ℝ) (D : ℕ → Sample) : Prop where
  degree : Poly L (fun i => ((D i).degree:ℝ))
  height : Poly L (fun i => (D i).bitsH)
  coefficients : Envelope L none (fun i => ((D i).coeff:ℝ))
  norm : parameters L D
  positive : ∀ᶠ i in atTop, 0 ≤ (D i).H
  gap : PositiveGap L (savings L ε)
  small : Tendsto (savings L ε) atTop (𝓝 0)
  valid : ∀ᶠ i in atTop, Certified (D i) (level L ε i)

lemma Control.conclusion (h : Control L ε D) (norm : parameters L D)
    (counts : ∀ᶠ i in atTop, ((D i).count:ℝ) ≤ (level L ε i)^5 ∧ 1 ≤ (D i).H)
    (valid : ∀ᶠ i in atTop, Certified (D i) (level L ε i)) : Conclusion L ε D := by
  have poly : Poly L (fun i => ((D i).count:ℝ)) :=
    ((polynomial L ε).pow 5).le (counts.mono fun _ hi => ⟨Nat.cast_nonneg _,hi.1⟩)
  have deg : Poly L (fun i => ((D i).degree:ℝ)) := by
    simpa only [Sample.degree,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      ((Poly.const L 2).mul poly).add (Poly.const L 2)
  have mass : Poly L (fun i => (D i).bitsH) :=
    (((Poly.const L 2).mul (poly.add (Poly.const L 1))).mul (h.memory.add (Poly.const L 1))).le
      (Eventually.of_forall fun i => (D i).height)
  refine ⟨deg,mass,Envelope.ordinary mass ?_,norm,counts.mono (fun _ hi => zero_le_one.trans hi.2),
    gap_positive h.exponent,gap_tends h.exponent,valid⟩
  filter_upwards with i
  rw [Sample.bitsH,Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_add_of_nonneg_left zero_le_one

theorem both (hM : 1 ≤ M) (h : Control L ε D) (norm : parameters L D)
    (valid : ∀ᶠ i in atTop, Both (D i) M (level L ε i)) :
    Conclusion L ε D :=
  h.conclusion norm (valid.mono fun _ hi => ⟨hi.1.outputs,hi.2.2.scale⟩)
    (two_phase hM h valid)

theorem alone (hc : c < 1) (h : Control L ε D) (norm : parameters L D)
    (valid : ∀ᶠ i in atTop, Alone (D i) c (level L ε i)) :
    Conclusion L ε D :=
  h.conclusion norm (valid.mono fun _ hi => ⟨hi.1.outputs,hi.2.2.scale⟩)
    (one_phase hc h valid)

end Series
end AtgCheck.Route
