import AtgCheck.FrameSelection

/-! Corollary 5.9 in OpenAI's rational price model. Compactness imposes
all the reflection identities at once. Successive reflections, rather than
an assumed classification of tensor functionals, give invariance under
arbitrary labeled congruences. -/
noncomputable section
namespace AtgCheck.Frame
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube TensorRate
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Type}

def Symmetric (p : Price ℚ E) : Prop :=
  ∀ v : E, p.pull (ℝ ∙ v)ᗮ.reflection = p

private lemma project_reflect (M : Submodule ℝ E) [FiniteDimensional ℝ M] (v : M) :
    M.orthogonalProjectionOnto ∘ (ℝ ∙ (v : E))ᗮ.reflection =
      (ℝ ∙ v)ᗮ.reflection ∘ M.orthogonalProjectionOnto := by
  funext x
  simp only [Function.comp_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, map_neg, map_sub, map_smul, map_nsmul,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.coe_norm]

private lemma closed_homog :
    IsClosed {p : Price ℚ E | FlatGrid.Homog p} := by
  simp only [FlatGrid.Homog, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_eq (Price.continuous_eval _) (continuous_const.mul (Price.continuous_eval x))

private structure Test (E : Type) where
  a : E
  b : E
  v : E
  x : Obj ℚ E
  eps : ℝ
  pos : 0 < eps

private def pass (t : Test E) : Set (Price ℚ E) :=
  {p | p.d t.a t.b = dist t.a t.b} ∩
    {p | |p t.x - p.pull (ℝ ∙ t.v)ᗮ.reflection t.x| ≤ t.eps}

private lemma pass_closed (t : Test E) : IsClosed (pass t) :=
  (isClosed_eq (Price.continuous_d ..) continuous_const).inter
    (isClosed_le ((Price.continuous_eval t.x).sub (Price.continuous_eval _)).abs continuous_const)

private def dom (s : Finset (Test E)) :=
  Submodule.span ℝ (↑((s.image fun t => t.a - t.b) ∪ s.image Test.v) : Set E)

private instance (s : Finset (Test E)) : FiniteDimensional ℝ (dom s) :=
  FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)

private lemma dom_v (s : Finset (Test E)) (t : s) : t.val.v ∈ dom s :=
  Submodule.subset_span (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, t.property, rfl⟩)))

private lemma dom_d (s : Finset (Test E)) (t : Test E) (ht : t ∈ s) : t.a - t.b ∈ dom s :=
  Submodule.subset_span (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨_, ht, rfl⟩)))

variable [Laws]

private lemma finite_pass (seed : Seeds) (s : Finset (Test E)) :
    ({p : Price ℚ E | ∀ a b, p.d a b ≤ dist a b} ∩
      {p | FlatGrid.Homog p} ∩ ⋂ i ∈ s, pass i).Nonempty := by
  let M := dom s
  let π := M.orthogonalProjectionOnto
  let v (t : s) : M := ⟨t.val.v, dom_v s t⟩
  let pull (t : s) := (v t, Obj.map π t.val.x)
  obtain ⟨ε, he, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ s, ε ≤ t.eps := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨1, by norm_num, by simp [h]⟩
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image s Test.eps h
    exact ⟨i.eps, i.pos, hmin⟩
  obtain ⟨q,hq,hh,h⟩ := approximate seed (Finset.univ.image pull) he
  refine ⟨q.pull π, ⟨?_, ?_⟩, Set.mem_iInter₂.mpr ?_⟩
  · intro a b
    rw [Price.d_pull, hq, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact M.norm_orthogonalProjectionOnto_apply_le _
  · intro c hc x
    rw [← Price.pull_comp, show π ∘ (c • ·) = fun i => c • π i from
      funext fun i => map_smul π c i]
    exact hh.place hc π x
  intro t ht
  constructor
  · change (q.pull π).d t.a t.b = dist t.a t.b
    rw [Price.d_pull, hq, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact M.norm_orthogonalProjectionOnto_apply (dom_d _ _ ht)
  · let j : s := ⟨t,ht⟩
    have b := (h (pull j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).trans (hε t ht)
    change |q.pull π t.x - (q.pull π).pull (ℝ ∙ ((v j):E))ᗮ.reflection t.x| ≤ t.eps
    rw [← Price.pull_comp, project_reflect, Price.pull_comp]
    exact b

theorem invariant (seed : Seeds) :
    ∃ p : Price ℚ E, p.d = dist ∧ FlatGrid.Homog p ∧ Symmetric p := by
  have compact := (Laws.compact (K := ℚ) (dist : E → E → ℝ)).inter_right closed_homog
  obtain ⟨p, ⟨_,hh⟩, hp⟩ := compact.inter_iInter_nonempty pass pass_closed (finite_pass seed)
  refine ⟨p, ?_, hh, ?_⟩
  · funext a b
    exact (Set.mem_iInter.mp hp ⟨a,b,0,0,1,zero_lt_one⟩).1
  intro v
  apply Price.ext
  intro x
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  rw [abs_sub_comm]
  by_contra! h
  exact (half_lt_self h).not_ge
    (Set.mem_iInter.mp hp ⟨0,0,v,x,_,half_pos h⟩).2


omit [Laws] in
lemma gram_of_dist (f g : S → E) (h : ∀ i j, dist (f i) (f j) = dist (g i) (g j))
    (o i j : S) :
    inner ℝ (f i - f o) (f j - f o) = inner ℝ (g i - g o) (g j - g o) := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, h]

omit [Laws] in
private lemma align {p : Price ℚ E} (hs : Symmetric p)
    (x : Obj ℚ S) (f g : S → E)
    (h : ∀ i j, inner ℝ (f i) (f j) = inner ℝ (g i) (g j))
    (s : Finset S) :
    ∃ b : S → E, (∀ i j, inner ℝ (b i) (b j) = inner ℝ (g i) (g j)) ∧
      (∀ i ∈ s, b i = g i) ∧ p.pull b x = p.pull f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,h,by simp,rfl⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb, fixed, same⟩ := ih
    let R := (ℝ ∙ (b i - g i))ᗮ.reflection
    refine ⟨R ∘ b, fun j k => (R.inner_map_map (b j) (b k)).trans (hb _ _), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · apply Submodule.reflection_sub
        have t := hb j j
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at t
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp t
      · rw [Function.comp_apply, fixed j hj]
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
          ← hb i j, fixed j hj, sub_self]
    · rw [Price.pull_comp, show p.pull R = p from hs _, same]

/-- This includes coincident labels, zero tensors and arbitrary translations.
Only the finite support of the tensor needs to be aligned. -/
theorem congruence {p : Price ℚ E} (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (hs : Symmetric p) (f g : S → E)
    (h : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    p.pull f = p.pull g := by
  cases isEmpty_or_nonempty S with
  | inl h0 => rw [Subsingleton.elim f g]
  | inr ne =>
    obtain ⟨o⟩ := ne
    apply Price.ext
    intro x
    obtain ⟨r, rfl⟩ := x.exists_rep
    let s := r.lay.finite_supp.toFinset
    obtain ⟨b, _, hb, hv⟩ := align hs r.obj (fun i => f i - f o)
      (fun i => g i - g o) (gram_of_dist f g h o) s
    have same (u v : S → E) (eq : ∀ i ∈ s, u i = v i) :
        p.pull u r.obj ≤ p.pull v r.obj := by
      have zero : ∑ i ∈ s, p.d (u i) (v i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hp, eq i hi, dist_self]
      have e := Laws.move p r s (by simp [s]) u v
      rw [zero, zero_mul, add_zero] at e
      exact e
    have eq := (same _ _ hb).antisymm (same _ _ (fun i hi => (hb i hi).symm))
    rw [hv] at eq
    simp only [sub_eq_add_neg, translation hp hh] at eq
    exact eq

end AtgCheck.Frame
