import AtgCheck.TagRoutePackets

/-! One increment of either outer mesh or the restoration mesh. The rounding term is paid after the smooth increment, so no bound on the gradient of the perturbation is needed. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Box
open AtgCheck.Probe.Family
variable [Fintype I] {q : I → Atom} {x y z u v : I → ℝ} {H : ℝ}

namespace Regular
variable (r : Regular q n H)
include r

variable {σ h r₀ : ℝ}

lemma change (hs : 0 < s) (hz : 0 ≤ z)
    (data : ∀ i, |u i| ≤ H^2) (step : 0 ≤ h)
    (rate : |r₀| ≤ 1) (dt : t-s = h*r₀) :
    normN n (shift q s t z (z+h • u)) ≤ 2*h*H^3 := by
  apply le_trans (bound q (r.grad_norm (feasible q hs hz)))
  rw [add_sub_cancel_left,norm_scale,abs_of_nonneg step,dt,abs_mul,abs_of_nonneg step]
  have d : normN n u ≤ H^3 := by
    rw [show H^3=H*H^2 by ring]
    exact r.norm (sq_nonneg _) data
  have p := r.positive
  linarith only [mul_le_mul_of_nonneg_left d step,
    mul_le_mul_of_nonneg_right rate (show 0 ≤ h*H^3 by positivity)]

lemma remainder (hs : 0 < s) (hσ : 0 < σ) (ht : σ ≤ t) (hz : 0 ≤ z)
    (data : ∀ i, |u i| ≤ H^2) (step : 0 ≤ h)
    (rate : |r₀| ≤ 1) (dt : t-s = h*r₀) :
    normN n (shift q s t z (z+h • u))^2/(4*(t*(1/H))) ≤ H^7*h^2/σ := by
  have p := r.positive
  refine le_trans (div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nn ..) (r.change hs hz data step rate dt) 2)
    (show 0 < 4*(σ*(1/H)) by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
      (one_div_pos.mpr p).le) (by norm_num))) ?_
  exact le_of_eq (by field_simp; ring)

lemma increment (hs : 0 < s) (hσ : 0 < σ) (ht : σ ≤ t)
    (hz : 0 ≤ z) (hv : 0 ≤ v) (data : ∀ i, |u i| ≤ H^2)
    (step : 0 ≤ h) (rate : |r₀| ≤ 1) (dt : t-s = h*r₀)
    (cost : innerN n u (arg q s z) - r₀*value q n (arg q s z) ≤ a)
    (err : 0 ≤ ε) (hround : ∀ i, |v i - (h • u) i| ≤ ε) :
    dual q n t (z+v) ≤ dual q n s z + h*a + H^7*h^2/σ + H^2*ε := by
  have p := lt_of_lt_of_le hσ ht
  have e := r.demand_swap (u:=z+h • u) p (add_nonneg hz hv) err (fun i => by
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    exact hround i)
  apply e.trans
  refine add_le_add (le_trans (upper q (z:=z) hs p (one_div_pos.mpr r.positive) r.strong) ?_) le_rfl
  refine add_le_add (add_le_add le_rfl ?_) (r.remainder hs hσ ht hz data step rate dt)
  rw [drift,add_sub_cancel_left,scale_inner,dt,mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left cost step

end Regular

end Box

end AtgCheck.TagRoute
