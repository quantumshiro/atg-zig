import AtgCheck.AverageMix

/-! The exceptional test on the original, uncentered loads.
The estimate counts a base at most once, even with several bad slices. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

variable {R : ℕ} (f : V → Rows H I) (G : V → Finset (Finset H))
  (S : Fin R → Finset H) (M : J → H →+ Bits I)
variable (x : ℝ)

def bad (p : Pick H J) :=
  univ.filter fun v => ∃ i,
    ((S i).card:ℝ)*(μ (f v)+x) < slice (f v) (S i) p

omit [Fintype J] in
lemma good (p : Pick H J) {v} (hv : v ∉ bad f S x p) (i : Fin R) :
    slice (f v) (S i) p ≤ ((S i).card:ℝ)*(μ (f v)+x) := by
  exact le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _,i,h⟩)

variable {S G x}

omit [Fintype J] in
theorem tail (shape : Shape R G S) (hx : 0≤x) (p : Pick H J) :
    ((bad f S x p).card:ℝ)*(Fintype.card H*x)^2 ≤ (R:ℝ)^2*dispersion f S p := by
  let e (v) := ∑ i, (slice (center (f v)) (S i) p)^2
  have b (v) (hv : v ∈ bad f S x p) : (Fintype.card H*x)^2 ≤ (R:ℝ)^2*e v := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
    have q : (Fintype.card H:ℝ)*x ≤ R*slice (center (f v)) (S i) p := by
      rw [slice_center,← shape.equal i,Nat.cast_mul,mul_comm ((S i).card:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have r : (slice (center (f v)) (S i) p)^2 ≤ e v :=
      single_le_sum (f:=fun j => (slice (center (f v)) (S j) p)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    exact (pow_le_pow_left₀ (by positivity) q 2).trans
      ((mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_left r (by positivity)))
  have u := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,← mul_sum] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))

omit [Fintype J] in
theorem count {D : ℝ} (shape : Shape R G S) (hx : 0<x) (p : Pick H J)
    (rms : ∑ v, rms2 (f v) ≤ Fintype.card V * (D*x)^2)
    (e : dispersion f S p ≤ 2*mass f) :
    ((bad f S x p).card:ℝ)*Fintype.card H ≤ 2*Fintype.card V * D^2 * R^2 := by
  have z := (tail f shape hx.le p).trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  have b := z.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rms
      (Nat.cast_nonneg (Fintype.card H))) (by norm_num)) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0<(Fintype.card H:ℝ)*x^2 by positivity)
  linarith only [b]

def squared (f : V → Rows H I) := ∑ v, ∑ q, ∑ i, (f v q i)^2

omit [Field H] in
lemma normalize : squared f = (Fintype.card (Bits I):ℝ)*mass f := by
  simp only [squared,mass,rms2,area,mul_sum,Fintype.card_mul_expect]

variable (G)

def deviations (p : Pick H J) := ∑ v, ∑ g ∈ G v, ∑ i,
  (work (f v) M g p i - g.card*μ (f v))^2

omit [Fintype J] in
lemma total_deviation (p : Pick H J) :
    deviations f G M p = (Fintype.card (Bits I):ℝ)*spread f G M p := by
  simp only [deviations,← group_center,spread,block,mul_sum,Fintype.card_mul_expect]
  rfl

variable {M G} [Nonempty J]

theorem choice {D : ℝ} (shape : Shape R G S) (sm : Smooth M (1/R)) (hx : 0<x)
    (rms : ∑ v, rms2 (f v) ≤ Fintype.card V * (D*x)^2) :
    ∃ p, ((bad f S x p).card:ℝ)*Fintype.card H ≤ 2*Fintype.card V * D^2 * R^2 ∧
      deviations f G M p ≤ 4*squared f := by
  obtain ⟨p,a,b⟩ := simultaneous f shape sm
  refine ⟨p,count f shape hx p rms a,?_⟩
  rw [total_deviation,normalize,mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end AtgCheck.Repack
