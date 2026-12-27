import AtgCheck.TagRouteRegular

/-! The clipping budget, bounds on f, and the errors from perturbing a demand or the base of a divergence. -/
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

lemma inner (hx : Family.Box q x) (ha : 0 ≤ a) (h : ∀ i, |z i| ≤ a) :
    |innerN n z x| ≤ H^2*a := by
  rw [sq,mul_assoc, mul_comm H a]
  exact r.total_abs (mul_nonneg ha r.positive.le)
    (fun i => (abs_mul _ _).le.trans (mul_le_mul (h i) (r.abs hx i) (abs_nonneg _) ha))

lemma direct (hz : 0 ≤ z) (h : ∀ i, z i ≤ H^2) :
    innerN n (top q) z ≤ H^4 := by
  rw [swap_inner,show H^4 = H^2*H^2 by ring]
  exact (le_abs_self _).trans (r.inner (x:=top q) (fun j => ⟨(q j).length,le_rfl⟩)
    (sq_nonneg H) (fun i => (abs_of_nonneg (hz i)).le.trans (h i)))

lemma clipped (hs : 0 < s) (unit : s ≤ 1) (hz : 0 ≤ z) :
    dual q n s z = dual q n s (clip (H^2) z) + innerN n (top q) (z-clip (H^2) z) ∧
    dual q n s (clip (H^2) z) ≤ H^4 := by
  have c : 0 ≤ clip (H^2) z := fun i => le_min (sq_nonneg H) (hz i)
  exact ⟨Box.clipped q hs (r.cap_grad unit), (upper_bound q hs c).trans
    (r.direct c fun i => min_le_left ..)⟩

lemma cost (hx : Family.Box q x) : value q n x ≤ H^4 := by
  have d := Family.nonnegative q n x 0
  have a : value q n 0 = 0 := by simp [value,totalN,Atom.value_zero]
  have b : innerN n (Family.grad q x) (0-x) = -innerN n (Family.grad q x) x := by
    simp [innerN,neg_div]
  rw [divergence,a,b] at d
  have w := (le_abs_self _).trans (r.inner hx (sq_nonneg _) (r.grad hx))
  linarith

lemma cost_swap (hx : Family.Box q x) (ha : 0 ≤ a) (h : ∀ i, |x i-y i| ≤ a) :
    value q n x ≤ value q n y + H^3*a := by
  have m := Family.nonnegative q n x y
  have b : |innerN n (Family.grad q x) (y-x)| ≤ H*(H^2*a) := by
    apply r.total_abs (mul_nonneg (sq_nonneg _) ha)
    intro i
    rw [abs_mul,Pi.sub_apply,abs_sub_comm]
    exact mul_le_mul (r.grad hx i) (h i) (abs_nonneg _) (sq_nonneg H)
  unfold divergence at m
  linarith [(abs_le.mp b).1]

lemma divergence_swap (hy : Family.Box q y) (hx : Family.Box q x)
    (ha : 0 ≤ a) (h : ∀ i, |x i-u i| ≤ a) :
    divergence q n y x ≤ divergence q n y u + H^3*a := by
  rw [exact_divergence,exact_divergence]
  have b : totalN n (fun i => (q i).rem (y i) (x i)-(q i).rem (y i) (u i)) ≤ H*(H*a*H) := by
    have p := r.positive
    apply r.total (by positivity)
    intro i
    have e := ((q i).smooth (u i) (x i)).trans
      (mul_le_mul_of_nonneg_right (r.smooth _) (abs_nonneg _))
    have f := (e.trans (mul_le_mul_of_nonneg_left (h i) p.le))
    have j := mul_le_mul f (r.sub hy hx i) (abs_nonneg _) (mul_nonneg p.le ha)
    rw [← abs_mul] at j
    have z := (q i).rem_nn (u i) (x i)
    unfold Atom.rem at *
    linarith [(abs_le.mp j).1]
  simp only [totalN,sum_sub_distrib,sub_div] at *
  linarith

lemma demand_swap (hs : 0 < s) (hz : 0 ≤ z) (ha : 0 ≤ a) (h : ∀ i, |z i-u i| ≤ a) :
    dual q n s z ≤ dual q n s u + H^2*a := by
  have d := Box.lower q (n:=n) (s:=s) (z:=z) (u:=u) hs
  have b := r.inner (z:=u-z) (feasible q hs hz) ha (fun i => by
    rw [Pi.sub_apply,abs_sub_comm]; exact h i)
  rw [drift,sub_self,zero_mul,sub_zero] at d
  linarith [(abs_le.mp b).1]

end Regular

end Box

end AtgCheck.TagRoute
