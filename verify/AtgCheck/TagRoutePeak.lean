import AtgCheck.ProbeReplay

/-! The exact scalar maximizer of z x − s f(x) on the closed interval, including the lower face, the hinge, and clipping at the upper face. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Peak
variable (q : Atom)

def root (s z : ℝ) :=
  if z ≤ 2*s*q.c*q.center then z/(2*s*q.c)
  else q.center+(z-2*s*q.c*q.center)/(2*s*(q.c+q.b))

def point (s z : ℝ) := min q.cap (root q s z)
def utility (s z x : ℝ) := z*x-s*q.value x
def conjugate (s z : ℝ) := utility q s z (point q s z)

variable {q}
lemma root_pos (hs : 0 < s) (hz : 0 ≤ z) : 0 ≤ root q s z := by
  have a := q.positive
  have b := q.convex
  unfold root
  split
  · positivity
  next h => exact add_nonneg q.offset (div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (by positivity))

lemma inside (hs : 0 < s) (hz : 0 ≤ z) :
    0 ≤ point q s z ∧ point q s z ≤ q.cap :=
  ⟨le_min q.length (root_pos hs hz),min_le_left ..⟩

lemma stationary (q : Atom) (hs : 0 < s) :
    s*q.grad (root q s z) = z := by
  have c := q.positive
  have g := q.convex
  unfold root
  split
  next h =>
    have b := (div_le_iff₀ (show 0 < 2*s*q.c by positivity)).mpr
      (h.trans_eq (mul_comm _ _))
    rw [Atom.grad,hinge,max_eq_right (sub_nonpos.mpr b)]
    field_simp
    ring
  next h =>
    have u : 0 ≤ (z-2*s*q.c*q.center)/(2*s*(q.c+q.b)) :=
      div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (by positivity)
    rw [Atom.grad,hinge,add_sub_cancel_left,max_eq_left u]
    field_simp
    ring

lemma lower (q : Atom) (hs : 0 < s) : s*q.grad (point q s z) ≤ z :=
  (mul_le_mul_of_nonneg_left (q.grad_mono (min_le_right _ _)) hs.le).trans_eq (stationary q hs)

lemma demand (q : Atom) (hs : 0 < s) : s*(2*q.c)*point q s z ≤ z := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (q.grad_lb _) hs.le).trans (lower q hs)

lemma positive (hs : 0 < s) (h : 0 < point q s z) : 0 < z :=
  lt_of_lt_of_le (mul_pos (mul_pos hs (mul_pos (by norm_num) q.positive)) h) (demand q hs)

lemma complement (q : Atom) (hs : 0 < s) :
    z = s*q.grad (point q s z) ∨ point q s z = q.cap := by
  rcases le_total q.cap (root q s z) with h|h
  · exact Or.inr (min_eq_left h)
  left
  rw [point,min_eq_right h,stationary q hs]

lemma normal (hs : 0 < s) (h : x ≤ q.cap) :
    (z-s*q.grad (point q s z))*(x-point q s z) ≤ 0 := by
  rcases complement (z:=z) q hs with t|t
  · rw [← t,sub_self,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (lower q hs))
    (sub_nonpos.mpr (h.trans_eq t.symm))

lemma optimal (hs : 0 < s) (h : x ≤ q.cap) :
    utility q s z x + s*q.rem x (point q s z) ≤ conjugate q s z := by
  unfold utility conjugate
  unfold utility Atom.rem
  linarith only [normal (z:=z) hs h]

lemma maximum (hs : 0 < s) (h : x ≤ q.cap) : utility q s z x ≤ conjugate q s z :=
  (le_add_of_nonneg_right (mul_nonneg hs.le (q.rem_nn _ _))).trans (optimal hs h)

lemma max_unique (hs : 0 < s) (h : x ≤ q.cap) (eq : conjugate q s z ≤ utility q s z x) :
    x = point q s z := by
  by_contra e
  have d := (mul_pos q.positive (sq_pos_of_ne_zero (sub_ne_zero.mpr e))).trans_le
    (q.strong (point q s z) x)
  linarith [mul_pos hs d,optimal (z:=z) hs h]

end Peak

end AtgCheck.TagRoute
