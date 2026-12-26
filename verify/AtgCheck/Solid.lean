import AtgCheck.Rectangle
import AtgCheck.Flats

/-! Lemma 5.6. The same interpolation step as metric.fillCube, with
an arbitrary finite axis type, axis order and squared side lengths.
Unit weights give an isometry of the solid Euclidean cube. -/
noncomputable section
namespace AtgCheck.Box
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval
variable {X ι : Type*} [MetricSpace X] [Space X] [Fintype ι] [DecidableEq ι]

def score (w : ι → ℝ) (x y : ι → I) : ℝ :=
  ∑ i, ((x i:ℝ) - y i)^2 * w i

def rest (w : ι → ℝ) (x y : ι → I) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ((x j:ℝ) - y j)^2 * w j

lemma score_split (w : ι → ℝ) (x y : ι → I) (i : ι) :
    score w x y = ((x i:ℝ) - y i)^2 * w i + rest w x y i :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

lemma updated (w : ι → ℝ) (x y : ι → I) (i : ι) (r s : I) :
    score w (Function.update x i r) (Function.update y i s) =
      ((r:ℝ) - s)^2 * w i + rest w x y i := by
  rw [score_split _ _ _ i,Function.update_self,Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma rest_self (w : ι → ℝ) (x : ι → I) (i : ι) : rest w x x i = 0 := by
  simp [rest]

def ends (x : ι → I) (axes : List ι) : Prop :=
  ∀ i, i ∉ axes → x i = 0 ∨ x i = 1

def step (i : ι) (g : (ι → I) → X) (x : ι → I) : X :=
  chord (g (Function.update x i 0)) (g (Function.update x i 1)) (x i)

def fill (f : (ι → I) → X) (axes : List ι) : (ι → I) → X :=
  axes.foldr step f

omit [Fintype ι] in
lemma unchanged (f : (ι → I) → X) (axes : List ι) (x : ι → I)
    (h : ends x []) : fill f axes x = f x := by
  induction axes with
  | nil => rfl
  | cons i l ih =>
    change step i (fill f l) x = _
    unfold step
    rcases h i (by simp) with hx|hx
    · rw [hx,chord_zero,← hx,Function.update_eq_self]
      exact ih
    · rw [hx,chord_one,← hx,Function.update_eq_self]
      exact ih

lemma fill_dist (f : (ι → I) → X) (w : ι → ℝ)
    (corners : ∀ x y, ends x [] → ends y [] → dist (f x) (f y)^2 = score w x y)
    (axes : List ι) (x y : ι → I) (hx : ends x axes) (hy : ends y axes) :
    dist (fill f axes x) (fill f axes y)^2 = score w x y := by
  induction axes generalizing x y with
  | nil => exact corners x y hx hy
  | cons i l ih =>
    have pin (z : ι → I) (hz : ends z (i::l)) (r : I) (hr : r = 0 ∨ r = 1) :
        ends (Function.update z i r) l := by
      intro j hj
      by_cases e : j = i
      · simpa [e]
      · rw [Function.update_of_ne e]
        exact hz j (by simp [e,hj])
    have side (z : ι → I) (hz : ends z (i::l)) :
        dist (fill f l (Function.update z i 0)) (fill f l (Function.update z i 1))^2 = w i := by
      rw [ih _ _ (pin z hz 0 (.inl rfl)) (pin z hz 1 (.inr rfl)),updated,rest_self]
      norm_num
    rw [score_split _ x y i]
    apply rectangle _ _ _ _ (w i) (rest w x y i) (side x hx) _ _ _ _ (side y hy) (x i) (y i)
    all_goals
      rw [ih _ _ (pin x hx _ (by simp)) (pin y hy _ (by simp)),updated]
      norm_num

abbrev Solid (ι : Type*) [Fintype ι] := {z : EuclideanSpace ℝ ι // ∀ i, z i ∈ I}

def coord (x : Solid ι) (i : ι) : I := ⟨x.val i,x.property i⟩

/-- Data outside the vertices may be supplied arbitrarily. -/
theorem cube (f : (ι → I) → X)
    (corners : ∀ x y, ends x [] → ends y [] → dist (f x) (f y)^2 = score (fun _ => 1) x y)
    (axes : List ι) (all : ∀ i, i ∈ axes) :
    Isometry (fun z : Solid ι => fill f axes (coord z)) ∧
      ∀ z : Solid ι, ends (coord z) [] → fill f axes (coord z) = f (coord z) := by
  refine ⟨Isometry.of_dist_eq (fun x y => ?_),fun z => unchanged f axes (coord z)⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [fill_dist _ _ corners _ _ _ (fun i h => (h (all i)).elim) (fun i h => (h (all i)).elim),
      Subtype.dist_eq,EuclideanSpace.dist_sq_eq]
  simp [score,coord,Real.dist_eq,sq_abs]

end AtgCheck.Box
