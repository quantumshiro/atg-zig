import AtgCheck.ProbePicture

/-! The scalar atom of the routing potential. The linearization at the hinge is valid on both sides. Its remainder lies between the exact strong convexity bound and the smoothness bound. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

lemma hinge_nn : 0 ≤ hinge M a := le_max_right ..
lemma hinge_le (h : a ≤ M+1) : hinge M a ≤ 1 :=
  max_le (by linarith) zero_le_one

lemma hinge_remainder (M x y : ℝ) :
    (hinge M y - hinge M x)^2 ≤ hinge M y^2 - hinge M x^2 - 2*hinge M x*(y-x) ∧
    hinge M y^2 - hinge M x^2 - 2*hinge M x*(y-x) ≤ (y-x)^2 := by
  unfold hinge
  rw [max_def,max_def]
  split_ifs <;> constructor <;> nlinarith

structure Atom where
  cap : ℝ
  center : ℝ
  c : ℝ
  b : ℝ
  length : 0 ≤ cap
  offset : 0 ≤ center
  positive : 0 < c
  convex : 0 ≤ b

namespace Atom
variable (q : Atom) (x y : ℝ)

def value (x : ℝ) := q.c*x^2 + q.b*hinge q.center x^2

def grad (x : ℝ) := 2*(q.c*x + q.b*hinge q.center x)

def rem (y x : ℝ) := q.value y - q.value x - q.grad x * (y-x)

lemma value_nn : 0 ≤ q.value x :=
  add_nonneg (mul_nonneg q.positive.le (sq_nonneg _)) (mul_nonneg q.convex (sq_nonneg _))

lemma grad_zero : q.grad 0 = 0 := by
  simp [grad,hinge,q.offset]

lemma value_zero : q.value 0 = 0 := by
  simp [value,hinge,q.offset]

lemma grad_lb : 2*q.c*x ≤ q.grad x := by
  unfold grad
  linarith [mul_nonneg q.convex (hinge_nn (M:=q.center) (a:=x))]

lemma smooth : |q.grad y-q.grad x| ≤ 2*(q.c+q.b)*|y-x| := by
  unfold grad
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show q.c*y+q.b*hinge q.center y-(q.c*x+q.b*hinge q.center x) =
      q.c*(y-x)+q.b*(hinge q.center y-hinge q.center x) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos q.positive,abs_of_nonneg q.convex,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hinge_lipschitz ..) q.convex)

lemma lower : q.c*(y-x)^2 + q.b*(hinge q.center y-hinge q.center x)^2 ≤ q.rem y x := by
  unfold rem value grad
  have h := mul_le_mul_of_nonneg_left (hinge_remainder q.center x y).1 q.convex
  linarith

lemma upper : q.rem y x ≤ (q.c+q.b)*(y-x)^2 := by
  unfold rem value grad
  have h := mul_le_mul_of_nonneg_left (hinge_remainder q.center x y).2 q.convex
  linarith

lemma strong : q.c*(y-x)^2 ≤ q.rem y x :=
  (le_add_of_nonneg_right (mul_nonneg q.convex (sq_nonneg _))).trans (q.lower x y)

lemma convex_change : q.b*(hinge q.center y-hinge q.center x)^2 ≤ q.rem y x :=
  (le_add_of_nonneg_left (mul_nonneg q.positive.le (sq_nonneg _))).trans (q.lower x y)

lemma rem_nn : 0 ≤ q.rem y x :=
  (mul_nonneg q.positive.le (sq_nonneg _)).trans (q.strong x y)

lemma monotone : 2*q.c*(y-x)^2 ≤ (q.grad y-q.grad x)*(y-x) := by
  have a := q.strong y x
  have b := q.strong x y
  unfold rem at a b
  linarith

lemma grad_mono : Monotone q.grad := by
  intro x y h
  rcases h.eq_or_lt with rfl|g
  · exact le_rfl
  have a := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) q.positive.le) (sq_nonneg (y-x))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (a.trans (q.monotone _ _)) (sub_pos.mpr g))

lemma value_mono (lo : 0 ≤ x) (h : x ≤ y) : q.value x ≤ q.value y := by
  have m := q.rem_nn x y
  have g : 0 ≤ q.grad x := q.grad_zero.symm.le.trans (q.grad_mono lo)
  unfold rem at m
  linarith [mul_nonneg g (sub_nonneg.mpr h)]

end Atom

end AtgCheck.Probe
