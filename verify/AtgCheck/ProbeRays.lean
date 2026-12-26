import AtgCheck.ProbeColumns

/-! CAT on a pair of radial segments, with all errors retained before the limiting argument. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {p : Price ℚ (C × Layer k)} {q : Price ℚ (Points C k)}

def rays (q : Price ℚ (Points C k)) := q.pull Sum.inr

namespace Samples
variable (u : Samples p q M) (h : Columns p M H δ)

lemma parameter (m : 0 < M) (x : Ray k) (r : x.radius ≤ M) :
    x.radius/M ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg x.nonneg m.le,(div_le_one m).mpr r⟩

include u in
lemma reach (j : C) (x : Ray k) (r : x.radius ≤ M) :
    q.d (anchor j none) (sample j x) = x.radius/M * p.d (j,none) (j,some x.axis) := by
  rw [(u.on j x r).1,u.keep]

include u h in
lemma rest (j : C) (x : Ray k) (r : x.radius ≤ M) :
    q.d (sample j x) (anchor j (some x.axis)) ≤ M - x.radius + δ := by
  have ht := parameter h.radius x r
  rw [(u.on j x r).2,u.keep]
  apply (mul_le_mul_of_nonneg_left (h.arm j x.axis) (sub_nonneg.mpr ht.2)).trans
  rw [sub_mul,one_mul,mul_add,div_mul_cancel₀ _ h.radius.ne']
  linarith [mul_nonneg ht.1 h.slack]

variable [Laws]
include u h in
lemma width (j l : C) (x : Ray k) (r : x.radius ≤ M) :
    (rays q).d (j,x) (l,x) ≤ H := by
  have ht := parameter h.radius x r
  rw [rays,Price.d_pull]
  refine ((wl q).convex _ _ _ _ _ _ _ ht (u.on j x r) (u.on l x r)).trans ?_
  rw [u.keep,u.keep]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (h.width j l _) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (h.width j l _) ht.1)).trans
  exact le_of_eq (by ring)

include u h in
lemma opposite (j : C) (x : Ray k) (r : x.radius ≤ M) :
    2*x.radius ≤ (rays q).d (j,x) (j,⟨flip x.axis,x.radius,x.nonneg⟩) + 3*δ := by
  let y : Ray k := ⟨flip x.axis,x.radius,x.nonneg⟩
  have tri := d_rect q (anchor j (some x.axis)) (sample j x) (sample j y)
    (anchor j (some y.axis))
  rw [u.keep,d_comm _ (anchor ..) (sample ..)] at tri
  rw [rays,Price.d_pull]
  change 2*x.radius ≤ q.d (sample j x) (sample j y) + 3*δ
  have v : 2*M ≤ p.d (j,some x.axis) (j,some y.axis) + δ := h.catalyst j x.axis
  have w : q.d (sample j y) (anchor j (some y.axis)) ≤ M - x.radius + δ :=
    u.rest h j y r
  linarith [u.rest h j x r]

include u h in
lemma triangle (j : C) (x y : Ray k) (r : x.radius ≤ M) (s : y.radius ≤ M) :
    (rays q).d (j,x) (j,y)^2 ≤
      (x.radius^2-x.radius*y.radius) * (p.d (j,none) (j,some x.axis) / M)^2 +
      (y.radius^2-x.radius*y.radius) * (p.d (j,none) (j,some y.axis) / M)^2 +
      x.radius*y.radius * (dist (dir x.axis) (dir y.axis) + (1+2*δ)/M)^2 := by
  have rx := parameter h.radius x r
  have ry := parameter h.radius y s
  have first := d_cmp q rx (u.on j x r) (sample j y)
  have second := d_cmp q ry (u.on j y s) (anchor j (some x.axis))
  rw [d_comm _ (sample j y),u.keep,u.keep,u.keep,d_comm p (j,some y.axis)] at second
  rw [u.reach j y s,u.keep] at first
  have third := pow_le_pow_left₀ (d_nn p _ _)
    (show p.d (j,some x.axis) (j,some y.axis) ≤
      M * dist (dir x.axis) (dir y.axis) + (1+2*δ) by linarith [h.cross j x.axis y.axis]) 2
  rw [rays,Price.d_pull]
  change q.d (sample j x) (sample j y)^2 ≤ _
  apply first.trans
  refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left second rx.1)) le_rfl).trans ?_
  have hm := h.radius
  field_simp
  have hx := x.nonneg
  have hy := y.nonneg
  linear_combination M*x.radius*y.radius*third


include u h in
lemma bound (j l : C) (x y : Ray k) (r : x.radius ≤ M) (s : y.radius ≤ M) :
    (rays q).d (j,x) (l,y) ≤ x.radius + H + y.radius + 2*δ := by
  have near (i : C) (z : Ray k) (a : z.radius ≤ M) :
      q.d (anchor i none) (sample i z) ≤ z.radius + δ := by
    have ht := parameter h.radius z a
    rw [u.reach _ _ a]
    apply (mul_le_mul_of_nonneg_left (h.arm i z.axis) ht.1).trans
    rw [mul_add,div_mul_cancel₀ _ h.radius.ne']
    exact add_le_add le_rfl (mul_le_of_le_one_left h.slack ht.2)
  rw [rays,Price.d_pull]
  refine (d_rect q (sample j x) (anchor j none) (anchor l none) (sample l y)).trans ?_
  rw [d_comm _ (sample ..),u.keep]
  linarith [h.width j l none,near j x r,near l y s]

variable [NeZero k]
omit [Laws] in
include u h in
lemma base (j : C) : q.d (anchor j none) (sample j (origin k)) = 0 := by
  rw [u.reach _ _ (by simpa using h.radius.le),origin_radius,zero_div,zero_mul]

include u h in
lemma centers (j l : C) :
    (rays q).d (j,origin k) (l,origin k) = p.d (j,none) (l,none) := by
  rw [rays,Price.d_pull,← u.keep]
  change q.d (sample j _) (sample l _) = _
  linarith [u.base h j,u.base h l,
    d_rect q (anchor j none) (sample j (origin k)) (sample l (origin k)) (anchor l none),
    d_rect q (sample j (origin k)) (anchor j none) (anchor l none) (sample l (origin k)),
    d_comm q (anchor j none) (sample j (origin k)),d_comm q (anchor l none) (sample l (origin k))]

include u h in
lemma reading (j l : C) (x : Ray k) (r : x.radius ≤ M) :
    p.d (j,none) (l,some x.axis) - M ≤
      (rays q).d (j,origin k) (l,x) - x.radius + δ := by
  rw [rays,Price.d_pull,← u.keep]
  change _ ≤ q.d (sample j _) (sample l x) - x.radius + δ
  linarith [u.base h j,u.rest h l x r,
    d_rect q (anchor j none) (sample j (origin k)) (sample l x) (anchor l (some x.axis))]

end Samples

end AtgCheck.Probe
