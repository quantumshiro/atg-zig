import AtgCheck.SplitGrid
import AtgCheck.Calculus

/-! An affine price certificate for the three letters of the split. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

open GradedSum

lemma affine {B Q : ℕ} (pos : Q ≠ 0) (a : ℝ) {b : ℝ} (hb : b = B/(B+Q : ℝ))
    (z l g : ℝ) :
    let c := (1-a-b)*z+a*l+b*g
    let u := l-z
    let v := (g-z)/(B+Q : ℝ)
    c + u*(-a) + v*(-(B:ℝ)) = z ∧
    c + u*(1-a) + v*(-(B:ℝ)) = l ∧
    c + u*(-a) + v*Q = g := by
  subst b
  have den : (0:ℝ) < B+Q := by positivity
  dsimp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

variable {K E : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [RCLike K] [Nontrivial E]
    {tile : Bundle E} {Z L G : tile.Index → K} {a b : ℝ} {s : Finset E}
    {Q B : ℕ} {m : Mode}

theorem pay [VolumeBound] (flat : AdmitsRationalPrice E) (on : tile.On s)
    (hs : Split (tile.Y K) Z L G a b)
    (table_ok : (table Z L G a B Q).Validates m B (tile.Y K))
    (pos : Q ≠ 0) (hb : b = B/(B+Q : ℝ)) {l : Letter → ℝ} (hl : Kraft l) :
    let w := tile.charge W
    let z := P (tensorObj tile.layout Z) + W s*l 0
    let d := w + excess tile L + W s*l 1
    let g := w + excess tile G + W s*l 2
    w ≤ (1-a-b)*z + a*d + b*g := by
  intro w z d g
  let := High.patch
  have calcP := High.basics.all K E
  obtain ⟨p0,hp0⟩ := calcP.attains (calcP.exists_spatial flat) (tensorObj tile.layout Z)
  have pz : 0 ≤ P (tensorObj tile.layout Z) := hp0 ▸ p0.1.nonneg _
  have hw := W_nonneg s
  have hz : 0 ≤ z := add_nonneg pz (mul_nonneg hw (hl.nonneg 0))
  have hd : w ≤ d := le_add_of_nonneg_right (le_max_left 0 _) |>.trans
    (le_add_of_nonneg_right (mul_nonneg hw (hl.nonneg 1)))
  have hg : w ≤ g := le_add_of_nonneg_right (le_max_left 0 _) |>.trans
    (le_add_of_nonneg_right (mul_nonneg hw (hl.nonneg 2)))
  obtain ⟨ha,hb'⟩ := fractions hs
  have ht := hs.pos
  by_cases big : w ≤ z
  · linarith only [mul_le_mul_of_nonneg_left big ht.le,
      mul_le_mul_of_nonneg_left hd ha,mul_le_mul_of_nonneg_left hg hb']
  have h : z ≤ w := le_of_not_ge big
  have den : (0:ℝ) < B+Q := by positivity
  have u := sub_nonneg.mpr (h.trans hd)
  have v := div_nonneg (sub_nonneg.mpr (h.trans hg)) den.le
  have costs (A : tile.Index → K) : P (tensorObj tile.layout A) ≤ w + excess tile A := by
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  have base := charge_nonneg tile
  have d0 := base.trans hd
  have g0 := base.trans hg
  have ep := affine pos a hb z d g
  apply coupon flat table_ok on hl u v (by positivity)
  intro p i _
  fin_cases i
  · change p.1 (tensorObj tile.layout Z) ≤
      _ + _ * (-a) + _ * ((↑(-(B:ℤ)) : ℝ)) - W s*l 0
    rw [Int.cast_neg,Int.cast_natCast,ep.1]
    exact (calcP.le_P p _).trans (le_sub_iff_add_le.mpr le_rfl)
  · change p.1 (tensorObj tile.layout L) ≤
      _ + _ * (1-a) + _ * ((↑(-(B:ℤ)) : ℝ)) - W s*l 1
    rw [Int.cast_neg,Int.cast_natCast,ep.2.1]
    exact ((calcP.le_P p _).trans (costs L)).trans (le_sub_iff_add_le.mpr le_rfl)
  · change p.1 (tensorObj tile.layout G) ≤
      _ + _ * (-a) + _ * ((↑(Q:ℤ) : ℝ)) - W s*l 2
    rw [Int.cast_natCast,ep.2.2]
    exact ((calcP.le_P p _).trans (costs G)).trans (le_sub_iff_add_le.mpr le_rfl)

end AtgCheck.Barrier
