import AtgCheck.AppScoredPoly

/-! Support values on nonempty compact sets of (point, score)
pairs. Convexity is not required for the estimates. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {P Q : Set (Pos E)} {ε : ℝ}

structure Body (P : Set (Pos E)) : Prop where
  compact : IsCompact P
  ne : P.Nonempty

def height (P : Set (Pos E)) (z : E) := sSup ((fun q => pay q z) '' P)

lemma Body.peak (h : Body P) (z : E) : ∃ q ∈ P, height P z = pay q z :=
  h.compact.exists_sSup_image_eq h.ne (f := fun q => pay q z) (by unfold pay; fun_prop)

lemma Body.le (h : Body P) {q : Pos E} (g : q ∈ P) (z : E) : pay q z ≤ height P z :=
  le_csSup (h.compact.image (f := fun q => pay q z) (by unfold pay; fun_prop)).bddAbove
    (Set.mem_image_of_mem _ g)

lemma Body.continuous (h : Body P) : Continuous (height P) :=
  h.compact.continuous_sSup (f := fun z q => pay q z) (by
    change Continuous (fun y : E × Pos E => pay y.2 y.1)
    unfold pay
    fun_prop)

lemma norm_pay (q : Pos E) (z : E) : ‖pay q z‖ ≤ (‖z‖ + 1) * ‖q‖ := by
  rw [add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm z q.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))) (norm_snd_le q))

lemma pay_dist {x y : Pos E} (d : dist x y ≤ ε) (z : E) :
    pay x z ≤ pay y z + ε * (‖z‖ + 1) := by
  have h : pay x z - pay y z = pay (x-y) z := by simp [pay,inner_sub_right]; ring
  rw [dist_eq_norm] at d
  rw [← sub_le_iff_le_add',h,mul_comm]
  exact (le_abs_self _).trans ((norm_pay _ _).trans
    (mul_le_mul_of_nonneg_left d (by positivity)))

lemma Body.integrable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    (h : Body P) (law : Logistic ν) : Integrable (height P) ν := by
  let := law.prob
  obtain ⟨q,_,hq⟩ := h.compact.exists_isMaxOn h.ne continuous_norm.continuousOn
  refine ((law.moment.norm.add (integrable_const (1:ℝ))).mul_const ‖q‖).mono'
    h.continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  obtain ⟨x,hx,g⟩ := h.peak z
  rw [g]
  exact (norm_pay _ _).trans (mul_le_mul_of_nonneg_left (hq hx) (by positivity))

omit [InnerProductSpace ℝ E] in
lemma finite_body (hs : s.Nonempty) : Body (s : Set (Pos E)) := ⟨s.finite_toSet.isCompact,hs⟩

lemma height_fin (hs : s.Nonempty) (z : E) : height (s : Set (Pos E)) z = top hs z := by
  have h := finite_body hs
  obtain ⟨x,hx,e⟩ := h.peak z
  obtain ⟨y,hy,f⟩ := top_at hs z
  exact le_antisymm (e.trans_le (pay_le hs hx z)) (f.trans_le (h.le hy z))

def plus (P Q : Set (Pos E)) := Set.image2 (· + ·) P Q

omit [InnerProductSpace ℝ E] in
lemma Body.plus (h : Body P) (g : Body Q) : Body (plus P Q) := by
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨y,hy⟩ := g.ne
  refine ⟨?_,x+y,x,hx,y,hy,rfl⟩
  have eq : Scored.plus P Q = (fun q : Pos E × Pos E => q.1 + q.2) '' (P ×ˢ Q) := by
    ext q
    simp [Scored.plus]
  rw [eq]
  exact (h.compact.prod g.compact).image continuous_add

lemma height_plus (h : Body P) (g : Body Q) (z : E) :
    height (plus P Q) z = height P z + height Q z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_,⟨x,hx,y,hy,rfl⟩,e⟩ := (h.plus g).peak z
    rw [e,pay_add]
    exact add_le_add (h.le hx z) (g.le hy z)
  obtain ⟨x,hx,e⟩ := h.peak z
  obtain ⟨y,hy,f⟩ := g.peak z
  rw [e,f,← pay_add]
  exact (h.plus g).le ⟨x,hx,y,hy,rfl⟩ z

omit [InnerProductSpace ℝ E] in
lemma Body.sample (h : Body P) (he : 0 < ε) :
    ∃ s : Finset (Pos E), s.Nonempty ∧ ↑s ⊆ P ∧ ∀ x ∈ P, ∃ y ∈ s, dist x y ≤ ε := by
  obtain ⟨t,sub,ft,cov⟩ := h.compact.finite_cover_balls he
  have c (x) (hx : x ∈ P) : ∃ y ∈ ft.toFinset, dist x y ≤ ε := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cov hx)
    obtain ⟨g,d⟩ := Set.mem_iUnion.mp hy
    exact ⟨y,ft.mem_toFinset.mpr g,(Metric.mem_ball.mp d).le⟩
  refine ⟨ft.toFinset,?_,by simpa using sub,c⟩
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨y,hy,_⟩ := c x hx
  exact ⟨y,hy⟩

end AtgCheck.Scored
