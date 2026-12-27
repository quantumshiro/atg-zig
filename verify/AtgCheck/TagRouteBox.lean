import AtgCheck.TagRouteConjugate

/-! The normalized conjugate over arbitrary finite products. The multiplier for each coordinate is independent of the normalization by the number of words. -/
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

def objective (n : ℕ) (s : ℝ) (z x : I → ℝ) := innerN n z x - s*value q n x
def arg (s : ℝ) (z : I → ℝ) := fun i => Peak.point (q i) s (z i)
def dual (n : ℕ) (s : ℝ) (z : I → ℝ) := objective q n s z (arg q s z)
def clip (a : ℝ) (z : I → ℝ) := fun i => min a (z i)

lemma split_objective (n : ℕ) :
    objective q n s z x = (∑ i, Peak.utility (q i) s (z i) (x i))/n := by
  simp only [objective,innerN,value,totalN,Peak.utility,sum_sub_distrib,
    ← mul_sum,sub_div,mul_div_assoc]

lemma split_dual (n : ℕ) :
    dual q n s z = (∑ i, Peak.conjugate (q i) s (z i))/n :=
  split_objective q n

omit [Fintype I] in
lemma feasible (hs : 0 < s) (hz : 0 ≤ z) : Family.Box q (arg q s z) :=
  fun i => Peak.inside hs (hz i)

omit [Fintype I] in
lemma demand (hs : 0 < s) (i : I) :
    s*grad q (arg q s z) i ≤ z i ∧ s*(2*(q i).c)*arg q s z i ≤ z i :=
  ⟨Peak.lower _ hs,Peak.demand _ hs⟩

lemma optimal (hs : 0 < s) (hx : Family.Box q x) :
    objective q n s z x + s*divergence q n x (arg q s z) ≤ dual q n s z := by
  rw [split_objective,split_dual,exact_divergence,totalN,← mul_div_assoc,
    mul_sum,← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => Peak.optimal hs (hx i).2) (Nat.cast_nonneg _)

lemma maximum (hs : 0 < s) (hx : Family.Box q x) : objective q n s z x ≤ dual q n s z :=
  (le_add_of_nonneg_right (mul_nonneg hs.le (Family.nonnegative ..))).trans (optimal q hs hx)

lemma unique [NeZero n] (hs : 0 < s) (hx : Family.Box q x)
    (v : dual q n s z ≤ objective q n s z x) : x=arg q s z := by
  by_contra e
  have d := Family.positive (q:=q) (n:=n) e
  linarith [mul_pos hs d,optimal (n:=n) (z:=z) q hs hx]

lemma nn (hs : 0 < s) : 0 ≤ dual q n s z := by
  rw [split_dual]
  exact div_nonneg (sum_nonneg (fun _ _ => Peak.nn _ hs)) (by positivity)

lemma zero (hs : 0 < s) : dual q n s 0 = 0 := by
  rw [split_dual]
  simp [Peak.free _ hs]

lemma scaled (hs : 0 < s) (ha : 0 < a) : dual q n (a*s) (a • z) = a*dual q n s z := by
  rw [split_dual,split_dual]
  simp only [Pi.smul_apply,smul_eq_mul,Peak.scaled _ hs ha,← mul_sum,mul_div_assoc]

lemma clipped (hs : 0 < s) (g : ∀ i, s*(q i).grad (q i).cap ≤ a) :
    dual q n s z = dual q n s (clip a z) + innerN n (top q) (z-clip a z) := by
  rw [split_dual,split_dual,innerN,← add_div,← sum_add_distrib]
  exact congrArg (fun v : ℝ => v/n) (sum_congr rfl fun i _ => Peak.clip hs (g i))

lemma lower_bound (hs : 0 < s) :
    innerN n z (top q) ≤ dual q n s z + s*value q n (top q) :=
  sub_le_iff_le_add.mp (maximum (z:=z) q hs (show Family.Box q (top q)
    from fun i => ⟨(q i).length,le_rfl⟩))

lemma upper_bound (hs : 0 < s) (hz : 0 ≤ z) :
    dual q n s z ≤ innerN n (top q) z := by
  rw [split_dual,innerN]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => Peak.cap hs (hz i)) (by positivity)

end Box

end AtgCheck.TagRoute
