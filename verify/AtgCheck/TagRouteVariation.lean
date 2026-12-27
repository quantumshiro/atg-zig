import AtgCheck.TagRouteNorm

/-! First derivatives of the demand potential and the strong-convexity stability estimate. The same remainder controls substitution, probe restoration and the two outer meshes. -/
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
variable [Fintype I] (q : I → Atom) {x y z u : I → ℝ}

def shift (s t : ℝ) (z u : I → ℝ) := (u-z) - (t-s) • grad q (arg q s z)
def drift (n : ℕ) (s t : ℝ) (z u : I → ℝ) :=
  innerN n (u-z) (arg q s z) - (t-s)*value q n (arg q s z)

omit [Fintype I] in
lemma shift_eq (i : I) :
    shift q s t z u i = Peak.change (q i) s t (z i) (u i) := rfl

lemma drift_eq :
    drift q n s t z u =
      (∑ i, ((u i-z i)*arg q s z i-(t-s)*(q i).value (arg q s z i)))/n := by
  simp only [drift,innerN,value,totalN,Pi.sub_apply,sum_sub_distrib,← mul_sum,
    sub_div,mul_div_assoc]

lemma lower (ht : 0 < t) :
    dual q n s z + drift q n s t z u ≤ dual q n t u := by
  rw [split_dual,drift_eq,split_dual,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun i _ => ?_)) (by positivity)
  rw [← add_sub_assoc]
  exact Peak.compare ht

lemma upper (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (g : ∀ i, c ≤ (q i).c) :
    dual q n t u ≤ dual q n s z + drift q n s t z u +
      normN n (shift q s t z u)^2/(4*(t*c)) := by
  rw [split_dual,split_dual,drift_eq,norm_sq,inner_sq,div_right_comm _ (n:ℝ),
    ← add_div,← add_div,sum_div _ _ (4*(t*c)),← sum_add_distrib,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun i _ => ?_)) (by positivity)
  rw [← add_sub_assoc,shift_eq]
  exact le_trans (Peak.upper hs ht)
    (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g i) ht.le) (by norm_num))))

lemma variation (hs : 0 < s) (ht : 0 < t) (g : ∀ i, c ≤ (q i).c) :
    2*t*c*normN n (arg q t u-arg q s z) ≤ normN n (shift q s t z u) := by
  let v := arg q t u-arg q s z
  have e : 2*t*c*normN n v^2 ≤ innerN n (shift q s t z u) v := by
    rw [norm_sq,inner_sq,innerN,← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g i) (by positivity))
      (sq_nonneg _)).trans (Peak.control hs ht)
  by_cases h : normN n v = 0
  · change 2*t*c*normN n v ≤ _
    rw [h,mul_zero]
    exact norm_nn ..
  have a := e.trans ((le_abs_self _).trans (inner_le ..))
  rw [sq,← mul_assoc] at a
  exact le_of_mul_le_mul_right a (lt_of_le_of_ne (norm_nn ..) (Ne.symm h))

lemma bound (h : normN n (grad q (arg q s z)) ≤ a) :
    normN n (shift q s t z u) ≤ normN n (u-z) + |t-s| * a :=
  (norm_sub ..).trans (add_le_add le_rfl ((norm_scale ..).le.trans
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))))

lemma stable (hs : 0 < s) (ht : 0 < t) (g : ∀ i, c ≤ (q i).c)
    (hc : 0 < c) (h : normN n (grad q (arg q s z)) ≤ a) :
    2*c*min s t*normN n (arg q t u-arg q s z) ≤ normN n (u-z)+a*|t-s| := by
  rw [mul_comm a]
  refine le_trans ?_ ((variation q hs ht g).trans (bound q h))
  rw [mul_right_comm 2 t c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..)
    (by positivity)) (norm_nn ..)

end Box

end AtgCheck.TagRoute
