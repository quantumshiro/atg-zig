import AtgCheck.Mesh

/-! Perturb both diagonal midpoints of a CAT(0) quadrilateral. The
deficit controls the change of a squared length on the opposite edge.
No bounded diameter is required. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
open scoped unitInterval

section
variable {X : Type} [MetricSpace X] [Space X]

lemma tilt (A B C D : X) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    t * (dist A B^2 + dist A D^2 - dist C B^2 - dist C D^2) ≤
      dist A B^2+dist A D^2+dist C B^2+dist C D^2-
        (dist A C^2+dist B D^2) + t^2*dist A C^2 := by
  let u : I := ⟨(1+t)/2,by constructor <;> linarith⟩
  have b := cn A C u B
  have d := cn A C u D
  have le := pow_le_pow_left₀ dist_nonneg (dist_triangle B (chord A C u) D) 2
  rw [dist_comm B A, dist_comm B C] at b
  rw [dist_comm D A, dist_comm D C] at d
  rw [dist_comm (chord A C u) D] at le
  dsimp only [u] at *
  linear_combination le + 2*b + 2*d + sq_nonneg (dist B (chord A C u) - dist D (chord A C u))

lemma sides (A B C D : X) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    t * |dist A B^2 - dist C D^2| ≤
      dist A B^2+dist A D^2+dist C B^2+dist C D^2-
        (dist A C^2+dist B D^2) + t^2*(dist A C^2+dist B D^2)/2 := by
  have a := tilt A B C D ht h
  have b := tilt B A D C ht h
  have z := tilt C D A B ht h
  have w := tilt D C B A ht h
  rw [dist_comm B A,dist_comm B C,dist_comm D A,dist_comm D C] at b w
  rw [dist_comm C A,dist_comm D B] at z w
  rcases le_total (dist C D^2) (dist A B^2) with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    linear_combination a/2 + b/2
  rw [abs_of_nonpos (sub_nonpos.mpr le)]
  linear_combination z/2 + w/2

end

variable {S : Type} (p : Price ℚ S)

theorem opposite (A B C D : S) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    t * |hop p A B - hop p C D| ≤ hop p A B+hop p A D+hop p C B+hop p C D-
      (hop p A C+hop p B D) + t^2*(hop p A C+hop p B D)/2 := by
  let := Cube.Geodesic.geometry (Rat.castHom ℂ)
  let f : Fin 4 → S := ![A,B,C,D]
  obtain ⟨Y,ms,space,q,g,d,e⟩ := Cube.Geodesic.realize (p.pull f)
  have eq (i j) : dist (g i) (g j) = p.d (f i) (f j) := by
    rw [← d,← Price.d_pull,e,Price.d_pull]
  have r := sides (g 0) (g 1) (g 2) (g 3) ht h
  simp only [eq] at r
  exact r

lemma perturb (A B C D : S) {t : ℝ} (ht : 0 ≤ t) :
    t * |hop p A B - hop p C D| ≤ 2*(hop p A C + hop p B D) +
      t^2*(hop p A B + hop p C D) := by
  have le : |p.d A B - p.d C D| ≤ p.d A C + p.d B D := by
    have l := d_rect p A C D B
    have r := d_rect p C A B D
    rw [d_comm p D B] at l
    rw [d_comm p C A] at r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold hop
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (d_nn p _ _) (d_nn p _ _))]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
    (add_nonneg (d_nn p _ _) (d_nn p _ _))) ht).trans
  linear_combination sq_nonneg (p.d A C-p.d B D) +
    sq_nonneg (p.d A C+p.d B D-t*(p.d A B+p.d C D)/2) +
    t^2/2 * sq_nonneg (p.d A B - p.d C D) + t^2/4 * sq_nonneg (p.d A B + p.d C D)

end AtgCheck.Poincare
