import AtgCheck.GatePrice

/-! The two terminal implementations of a single exterior split. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

namespace Gate
variable {E K : Type} [Field K] [PseudoMetricSpace E] {π : Price K E}
    {a b x y z : E} {t r c : ℝ}

variable {p d : ℕ}

lemma from_b (deg : Degree p c d) (s : Segment π a b z t) :
    (split deg.lt.le).Route true π a b b z ((1-t)*c+1) := by
  intro X _ L i j u v hi hj hu hv
  have : Nonempty (Blade p d) := blade_ne deg.lt.le
  have : Nonempty (Blade p (d+1)) := blade_ne deg.lt
  refine Fits.mono (hub π a b z L (T := Blade p d) (U := Blade p (d+1)) u
    (fun x w => create (j x) (v x).val w.val)
    (fun x q w => create (i x) q.val w.val)
    hu ?_ ?_ ?_) ?_
  · intro x y e
    simp only [hj _ _ e,hv _ _ e]
  · intro x y e
    simp only [hi _ _ e]
  · intro x
    change up (i x) (j x) (u x) (v x) = _
    unfold up
    apply Finset.sum_congr rfl
    intro w _
    exact mul_comm _ _
  change _ ≤ dist a b * (bits (Blade p d) + _)
  have hz := mul_nonneg (dist_nonneg (x := a) (y := b)) (sub_nonneg.mpr s.high)
  have ha := mul_le_mul_of_nonneg_right s.left (bits_nonneg (Blade p d))
  have hb := mul_le_mul_of_nonneg_right s.right (bits_nonneg (Blade p (d+1)))
  linarith [mul_le_mul_of_nonneg_left deg.up hz, mul_nonneg (dist_nonneg (x := a) (y := b)) s.low]

lemma from_a (deg : Degree p c d) (s : Segment π a b z t) :
    (split deg.lt.le).Route false π a b a z (-t*c+1) := by
  intro X _ L i j u v hi hj hu hv
  have : Nonempty (Blade p d) := blade_ne deg.lt.le
  have : Nonempty (Blade p (d-1)) := blade_ne (Nat.le_trans (Nat.sub_le ..) deg.lt.le)
  refine Fits.mono (hub π b a z L (T := Blade p d) (U := Blade p (d-1)) v
    (fun x w => create (j x) w.val (u x).val)
    (fun x q w => create (i x) w.val q.val)
    hv ?_ ?_ ?_) ?_
  · intro x y e
    simp only [hj _ _ e,hu _ _ e]
  · intro x y e
    simp only [hi _ _ e]
  · intro x
    rfl
  change _ ≤ dist a b * (bits (Blade p d) + _)
  have hz := mul_nonneg (dist_nonneg (x := a) (y := b)) s.low
  have ha := mul_le_mul_of_nonneg_right s.left (bits_nonneg (Blade p (d-1)))
  have hb := mul_le_mul_of_nonneg_right s.right (bits_nonneg (Blade p d))
  linarith [mul_le_mul_of_nonneg_left deg.down hz,
    mul_nonneg (dist_nonneg (x := a) (y := b)) (sub_nonneg.mpr s.high)]

end Gate
end AtgCheck.Motion
