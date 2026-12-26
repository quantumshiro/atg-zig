import AtgCheck.AppThreshold
import OAI.NumberTheory.Transcendence.TensorRate.GaussianLimit

/-! Proposition A.5. Build the zonotope of the code's projection
hyperplanes. The order attached to a pole works for every normal in
its chamber, including whenever some of the sites coincide. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

open TensorRate Pole DiagonalPrice MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable [Fintype I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (x : I → E)

def normals := ((univ.image x) ∪ (univ.image fun p : I × I => x p.1 - x p.2)).erase 0
def heights (g : E) (i : I) := ⟪g,x i⟫

omit [InnerProductSpace ℝ E] in
lemma site_normals (i : I) (e : x i ≠ 0) : x i ∈ normals x :=
  mem_erase.mpr ⟨e,mem_union_left _ (mem_image_of_mem x (mem_univ i))⟩

omit [InnerProductSpace ℝ E] in
lemma wall_normals (i j : I) (e : x i ≠ x j) : x i - x j ∈ normals x :=
  mem_erase.mpr ⟨sub_ne_zero.mpr e,mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩

lemma same_order (g h : E) (w : win (normals x) g = win (normals x) h) {o : I → ℕ}
    (hg : Orders (heights x g) o) : Orders (heights x h) o := by
  refine ⟨hg.inj,?_⟩
  intro i j le
  by_cases e : x j = x i
  · simp only [heights,e,le_refl]
  have q := congrFun w ⟨x j-x i,wall_normals x _ _ e⟩
  simp only [win,inner_sub_right,sub_pos,decide_eq_decide] at q
  exact le_of_not_gt fun bad => (hg.mono i j le).not_gt (q.mpr bad)

abbrev Chamber := Tag (normals x)

def reading (v : Chamber x) : I → ℕ :=
  let g := if w : ∃ h, win (normals x) h = v then w.choose else 0
  order (heights x g)

lemma reading_inj (v : Chamber x) : Function.Injective (reading x v) :=
  (order_orders _).inj

lemma reading_correct (g : E) :
    Orders (heights x g) (reading x (win (normals x) g)) := by
  let w : ∃ h, win (normals x) h = win (normals x) g := ⟨g,rfl⟩
  unfold reading
  rw [dif_pos w]
  exact same_order x _ _ w.choose_spec (order_orders _)

def later (v : Chamber x) (i : I) :=
  (univ.filter fun j => reading x v i ≤ reading x v j).image x

lemma later_self (v : Chamber x) (i : I) : x i ∈ later x v i :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)

lemma later_ne (v : Chamber x) (i : I) : (later x v i).Nonempty :=
  ⟨_,later_self x v i⟩

lemma later_support (g : E) (i : I) :
    support _ (later_ne x (win (normals x) g) i) g = heights x g i := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rcases (mem_filter.mp hj).2.eq_or_lt with e|h
    · rw [(reading_inj x _ e)]; exact le_rfl
    exact (reading_correct x g).mono _ _ h
  exact le_sup' (fun z => ⟪g,z⟫) (later_self x _ i)

lemma site_bound (g : E) (i : I) :
    |heights x g i| ≤ support _ (tips_ne (normals x)) g :=
  abs_le_tips _ (site_normals x i) _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma regular_normals : ∀ᵐ g ∂stdGaussian E, ∀ i ∈ normals x, ⟪g,i⟫ ≠ 0 := by
  change ∀ᵐ g ∂stdGaussian E, ∀ i ∈ ((normals x : Finset E) : Set E), ⟪g,i⟫ ≠ 0
  rw [ae_ball_iff (normals x).countable_toSet]
  intro i hi
  filter_upwards [regular (mem_erase.mp hi).1] with g hg
  rwa [real_inner_comm]



variable [Nonempty I] [Finite C]

def normalizer := Real.sqrt (2 * Real.pi)
def ordered (g : E) := greedy f (heights x g)
def expectation := normalizer * ∫ g, ordered f x g ∂stdGaussian E

abbrev arrival (v : Chamber x) (i : I) :=
  fee (stdGaussian E) normalizer (tips_ne (normals x)) (singleton_nonempty (0:E)) (x i)
    (tip (normals x) v)
abbrev delivery (v : Chamber x) (i : I) :=
  fee (stdGaussian E) normalizer (tips_ne (normals x)) (later_ne x v i) 0 (tip (normals x) v)

theorem gathering (sep : Separates f) :
    Integrable (ordered f x) (stdGaussian E) ∧
      (∑ v, ∑ i, weight f (reading x v) i * arrival x v i) =
        bits C * W (tips (normals x)) - expectation f x := by
  apply gaussian.flux (tips_ne (normals x)) (tip (normals x)) x (fun _ _ => {0})
    (fun _ _ => singleton_nonempty 0) (fun v => weight f (reading x v)) (bits C) (ordered f x)
  filter_upwards [regular_normals x] with g hg
  refine ⟨win (normals x) g,uniq_tips _ g hg,total f sep (reading_inj x _),?_,?_⟩
  · intro i
    simp only [support,sup'_singleton,inner_zero_right,sub_zero]
    exact (le_abs_self _).trans (site_bound x g i)
  simp only [support,sup'_singleton,inner_zero_right,sub_zero]
  exact greedy_independent f sep (reading_correct x g)

theorem distributing (sep : Separates f) :
    (∑ v, ∑ i, weight f (reading x v) i * delivery x v i) =
      bits C * W (tips (normals x)) + expectation f x := by
  have h := gaussian.flux (tips_ne (normals x)) (tip (normals x)) (fun _ : I => 0)
    (later x) (later_ne x) (fun v => weight f (reading x v)) (bits C)
    (fun g => -ordered f x g) (by
      filter_upwards [regular_normals x] with g hg
      refine ⟨win (normals x) g,uniq_tips _ g hg,total f sep (reading_inj x _),?_,?_⟩
      · intro i
        rw [inner_zero_right,zero_sub,later_support]
        exact (neg_le_abs _).trans (site_bound x g i)
      simp only [inner_zero_right,zero_sub,later_support,mul_neg,sum_neg_distrib]
      exact congrArg Neg.neg (greedy_independent f sep (reading_correct x g)))
  rw [integral_neg,mul_neg,sub_neg_eq_add] at h
  exact h.2

end AtgCheck.Abelian
