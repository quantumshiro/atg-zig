import AtgCheck.TagRoutePeak

/-! Clipping, homogeneous rescaling, and first variation of a one-coordinate maximum with an explicit quadratic error. -/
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

variable {q}

lemma high (hs : 0 < s) (h : s*q.grad q.cap ≤ z) : point q s z = q.cap := by
  apply min_eq_left
  by_contra! bad
  have m := q.monotone (root q s z) q.cap
  have u := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) q.positive) (sq_pos_of_pos (sub_pos.mpr bad))) m
  have v := pos_of_mul_pos_left u (sub_nonneg.mpr bad.le)
  linarith only [h,stationary (z:=z) q hs,mul_pos hs v]

lemma free (q : Atom) (hs : 0 < s) : conjugate q s 0 = 0 := by
  have d := (inside (q:=q) hs le_rfl).1
  have w : point q s 0 = 0 := d.antisymm'
    (le_of_not_gt fun h => (positive hs h).false)
  simp [conjugate,utility,w,q.value_zero]

lemma nn (q : Atom) (hs : 0 < s) : 0 ≤ conjugate q s z := by
  simpa [utility,q.value_zero] using maximum (z:=z) hs q.length

lemma cap (hs : 0 < s) (hz : 0 ≤ z) : conjugate q s z ≤ q.cap*z := by
  rw [conjugate,utility,mul_comm q.cap]
  exact (sub_le_self _ (mul_nonneg hs.le (q.value_nn _))).trans
    (mul_le_mul_of_nonneg_left (inside hs hz).2 hz)

lemma compare (ht : 0 < t) :
    conjugate q s z + (u-z)*point q s z - (t-s)*q.value (point q s z) ≤ conjugate q t u := by
  have h := maximum (z:=u) ht (show point q s z ≤ q.cap from min_le_left ..)
  rw [conjugate,utility]
  rw [utility] at h
  linarith

lemma scaled (q : Atom) (hs : 0 < s) (ha : 0 < a) :
    conjugate q (a*s) (a*z) = a*conjugate q s z := by
  apply le_antisymm
  · have h := maximum (z:=z) hs (show point q (a*s) (a*z) ≤ q.cap from min_le_left ..)
    rw [conjugate,utility]
    rw [utility] at h
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have h := maximum (z:=a*z) (mul_pos ha hs) (show point q s z ≤ q.cap from min_le_left ..)
  conv_lhs => rw [conjugate,utility]
  rw [utility] at h
  linarith

lemma clip (hs : 0 < s) (g : s*q.grad q.cap ≤ c) :
    conjugate q s z = conjugate q s (min c z) + q.cap*(z-min c z) := by
  rcases le_total c z with h|h
  · rw [min_eq_left h,conjugate,conjugate,high hs g,high hs (g.trans h)]
    unfold utility
    ring
  rw [min_eq_right h,sub_self,mul_zero,add_zero]

def change (q : Atom) (s t z u : ℝ) :=
  (u-z)-(t-s)*q.grad (point q s z)

lemma control (hs : 0 < s) (ht : 0 < t) :
    2*t*q.c*(point q t u-point q s z)^2 ≤
      change q s t z u*(point q t u-point q s z) := by
  have a := normal (z:=z) hs (show point q t u ≤ q.cap from min_le_left ..)
  have b := normal (z:=u) ht (show point q s z ≤ q.cap from min_le_left ..)
  unfold change
  linarith only [a,b,mul_le_mul_of_nonneg_left
    (q.monotone (point q s z) (point q t u)) ht.le]

lemma young {z : ℝ} (b : 0 < a) : z*x-a*x^2 ≤ z^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (z-2*a*x)]

lemma upper (hs : 0 < s) (ht : 0 < t) :
    conjugate q t u ≤ conjugate q s z + (u-z)*point q s z - (t-s)*q.value (point q s z) +
      (change q s t z u)^2/(4*(t*q.c)) := by
  let x := point q s z
  let y := point q t u
  have h := normal (z:=z) hs (show y ≤ q.cap from min_le_left ..)
  have g := mul_le_mul_of_nonneg_left (q.strong x y) ht.le
  have j := young (x:=y-x) (z:=change q s t z u) (mul_pos ht q.positive)
  unfold change at j ⊢
  unfold Atom.rem at g
  unfold conjugate utility
  dsimp [x,y] at *
  linarith only [h,g,j]

end Peak

end AtgCheck.TagRoute
