import AtgCheck.ProbeAtom

/-! Normalized inner product, potential and Bregman divergence on an arbitrary finite product. All derivatives use the normalization 1/n, including the unscaled coordinate gradient. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

def innerN (n : ℕ) [Fintype I] (x y : I → ℝ) := (∑ i, x i*y i)/n

def totalN (n : ℕ) [Fintype I] (x : I → ℝ) := (∑ i, x i)/n

namespace Family
variable {n : ℕ} [Fintype I] (q : I → Atom)
  {x y u : I → ℝ}

def top (i : I) := (q i).cap
def Box (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ top q i

def value (n : ℕ) (x : I → ℝ) := totalN n fun i => (q i).value (x i)

def grad (x : I → ℝ) (i : I) := (q i).grad (x i)

def divergence (n : ℕ) (y x : I → ℝ) :=
  value q n y - value q n x - innerN n (grad q x) (y-x)

lemma exact_divergence (n : ℕ) (x y : I → ℝ) :
    divergence q n y x = totalN n (fun i => (q i).rem (y i) (x i)) := by
  simp only [divergence,value,innerN,totalN,grad,Atom.rem,Pi.sub_apply,
    sum_sub_distrib,sub_div]

lemma value_nn (n : ℕ) (x : I → ℝ) : 0 ≤ value q n x :=
  div_nonneg (sum_nonneg fun _ _ => Atom.value_nn _ _) (by positivity)

lemma bound (n : ℕ) (h : Box q x) : value q n x ≤ value q n (top q) :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => (q i).value_mono _ _ (h i).1 (h i).2) (by positivity)

lemma strong (n : ℕ) (x y : I → ℝ) (lo : ∀ i, c ≤ (q i).c) :
    c * innerN n (y-x) (y-x) ≤ divergence q n y x := by
  rw [exact_divergence,innerN,totalN,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  rw [← sq]
  exact (mul_le_mul_of_nonneg_right (lo i) (sq_nonneg _)).trans ((q i).strong _ _)

lemma upper (n : ℕ) (x y : I → ℝ) (hi : ∀ i, (q i).c+(q i).b ≤ b) :
    divergence q n y x ≤ b * innerN n (y-x) (y-x) := by
  rw [exact_divergence,innerN,totalN,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  rw [← sq]
  exact ((q i).upper _ _).trans (mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _))

lemma nonnegative (n : ℕ) (x y : I → ℝ) : 0 ≤ divergence q n y x := by
  rw [exact_divergence]
  exact div_nonneg (sum_nonneg fun _ _ => Atom.rem_nn ..) (by positivity)

lemma smooth (n : ℕ) (x y : I → ℝ) (hi : ∀ i, 2*((q i).c+(q i).b) ≤ b) :
    innerN n (grad q y-grad q x) (grad q y-grad q x) ≤ b^2 * innerN n (y-x) (y-x) := by
  simp only [innerN,Pi.sub_apply,grad,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  have v := ((q i).smooth (x i) (y i)).trans
    (mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _))
  simpa only [sq_abs,mul_pow,← sq] using pow_le_pow_left₀ (abs_nonneg _) v 2

lemma positive [NeZero n] (hne : y ≠ x) :
    0 < divergence q n y x := by
  rw [exact_divergence]
  refine div_pos ?_ (Nat.cast_pos.mpr (NeZero.pos n))
  obtain ⟨i,h⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun i _ => Atom.rem_nn ..) ⟨i,mem_univ _,lt_of_lt_of_le
    (mul_pos (q i).positive (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) ((q i).strong _ _)⟩

end Family

end AtgCheck.Probe
