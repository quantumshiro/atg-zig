import OAI.NumberTheory.HeckeWeil.Flats.Euc.Parallel

/-! A simultaneous Kirszbraun extension for several columns. Moving the auxiliary Euclidean copies far apart imposes no restriction on cross-column distances. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Extend
variable [Fintype C]

def lift (D : ℝ) (j : C) (x : Space k) :
    WithLp 2 (Space k × EuclideanSpace ℝ C) :=
  WithLp.toLp _ (x, EuclideanSpace.single j D)

lemma distance (D : ℝ) (j l : C) (x y : Space k) :
    dist (lift D j x) (lift D l y)^2 =
      dist x y ^ 2 +
      dist (EuclideanSpace.single j D : EuclideanSpace ℝ C) (EuclideanSpace.single l D)^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,dist_eq_norm,dist_eq_norm]
  rfl

lemma within (D : ℝ) (j : C) (x y : Space k) :
    dist (lift D j x) (lift D j y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [distance,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]

lemma separate (D : ℝ) {j l : C} (h : j ≠ l) (x y : Space k) :
    D ≤ dist (lift D j x) (lift D l y) := by
  have e := PiLp.dist_apply_le (EuclideanSpace.single j D : EuclideanSpace ℝ C)
    (EuclideanSpace.single l D) j
  simp [EuclideanSpace.single,h] at e
  apply le_of_sq_le_sq _ dist_nonneg
  rw [distance]
  exact (sq_abs D).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) e 2).trans
    (le_add_of_nonneg_left (sq_nonneg _)))

variable [Laws] [Nonempty C]

lemma install [Finite X] [Finite I] [Nonempty X] (p : Price ℚ (C × X)) (f : X → Space k)
    (cap : ∀ j x y, p.d (j,x) (j,y) ≤ dist (f x) (f y)) (g : I → Space k) :
    ∃ q : Price ℚ (C × (X ⊕ I)),
      (∀ j l x y, q.d (j,.inl x) (l,.inl y) = p.d (j,x) (l,y)) ∧
      ∀ j x y, q.d (j,x) (j,y) ≤ dist (Sum.elim f g x) (Sum.elim f g y) := by
  obtain ⟨D,hD⟩ := (Set.finite_range (Function.uncurry p.d)).bddAbove
  let u (w : C × (X ⊕ I)) := lift D w.1 (Sum.elim f g w.2)
  let i (w : C × X) : C × (X ⊕ I) := (w.1,.inl w.2)
  have inj : Function.Injective i := by
    rintro ⟨j,x⟩ ⟨l,y⟩ h
    simpa [i] using h
  have bound (x y : C × X) : p.d x y ≤ dist (u (i x)) (u (i y)) := by
    obtain ⟨j,x⟩ := x
    obtain ⟨l,y⟩ := y
    change p.d (j,x) (l,y) ≤ dist (lift D j (f x)) (lift D l (f y))
    by_cases h : j=l
    · subst l
      rw [within]
      exact cap _ _ _
    exact (hD (Set.mem_range_self ((j,x),(l,y)))).trans (separate _ h _ _)
  obtain ⟨q,eq,c⟩ := kirsz p u i inj bound
  refine ⟨q,fun j l x y => eq (j,x) (l,y),fun j x y => ?_⟩
  exact (c (j,x) (j,y)).trans_eq (within ..)


lemma part (p : Price ℚ (C × X)) (o : X) (f : X → Space k)
    (cap : ∀ j x y, p.d (j,x) (j,y) ≤ dist (f x) (f y))
    (s : Finset X) (t : Finset (Space k)) :
    ∃ q : Price ℚ (C × Space k),
      (∀ j l x y, x ∈ s → y ∈ s → f x ∈ t → f y ∈ t →
        q.d (j,f x) (l,f y) = p.d (j,x) (l,y)) ∧
      ∀ j x y, x ∈ t → y ∈ t → q.d (j,x) (j,y) ≤ dist x y := by
  let r (x : Option s) := x.elim o Subtype.val
  let g : t → Space k := Subtype.val
  let v (w : C × Option s) := (w.1,r w.2)
  obtain ⟨q,eq,c⟩ := install (p.pull v) (f ∘ r) (fun j x y => by rw [Price.d_pull];exact cap j (r x) (r y)) g
  let u (x : Space k) : Option s ⊕ t := if h : x ∈ t then .inr ⟨x,h⟩ else .inl none
  let i (w : C × Space k) := (w.1,u w.2)
  have match_u (x : Space k) (h : x ∈ t) : Sum.elim (f ∘ r) g (u x) = x := by
    rw [show u x = Sum.inr ⟨x,h⟩ by simp [u,h]]
    rfl
  have tie (j : C) (x : X) (hx : x ∈ s) (ht : f x ∈ t) :
      q.d (j,u (f x)) (j,.inl (some ⟨x,hx⟩)) = 0 := by
    refine le_antisymm ((c ..).trans ?_) (d_nn ..)
    rw [match_u _ ht]
    exact (dist_self _).le
  refine ⟨q.pull i,?_,?_⟩
  · intro j l x y hx hy h g'
    rw [Price.d_pull]
    let a : C × (Option s ⊕ t) := (j,.inl (some ⟨x,hx⟩))
    let b : C × (Option s ⊕ t) := (l,.inl (some ⟨y,hy⟩))
    have e : q.d a b = p.d (j,x) (l,y) := (eq j l (some ⟨x,hx⟩) (some ⟨y,hy⟩)).trans (Price.d_pull ..)
    have h₁ : q.d (i (j,f x)) a = 0 := tie _ x hx h
    have h₂ : q.d (i (l,f y)) b = 0 := tie _ y hy g'
    linarith [d_rect q (i (j,f x)) a b (i (l,f y)),d_rect q a (i (j,f x)) (i (l,f y)) b,
      d_comm q a (i (j,f x)),d_comm q b (i (l,f y))]
  · intro j x y hx hy
    rw [Price.d_pull]
    exact (c j (u x) (u y)).trans_eq (by rw [match_u _ hx,match_u _ hy])


theorem simultaneous (p : Price ℚ (C × X)) (o : X) (f : X → Space k)
    (cap : ∀ j x y, p.d (j,x) (j,y) ≤ dist (f x) (f y)) :
    ∃ q : Price ℚ (C × Space k),
      (∀ j l x y, q.d (j,f x) (l,f y) = p.d (j,x) (l,y)) ∧
      ∀ j x y, q.d (j,x) (j,y) ≤ dist x y := by
  let D := Finset X × Finset (Space k)
  let U := Ultrafilter.of (atTop ×ˢ atTop : Filter D)
  have sub : (U : Filter D) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  choose P eq c using fun z : D => part p o f cap z.1 z.2
  have hs (x : X) : ∀ᶠ z in (U : Filter D), x ∈ z.1 :=
    (tendsto_fst.mono_left sub).eventually (eventually_finset_mem_atTop x)
  have ht (x : Space k) : ∀ᶠ z in (U : Filter D), x ∈ z.2 :=
    (tendsto_snd.mono_left sub).eventually (eventually_finset_mem_atTop x)
  have bdd (a b : C × Space k) : ∃ d, ∀ᶠ z in (U : Filter D), (P z).d a b ≤ d := by
    refine ⟨dist a.2 (f o) + p.d (a.1,o) (b.1,o) + dist (f o) b.2,?_⟩
    filter_upwards [hs o,ht (f o),ht a.2,ht b.2] with z ho hf ha hb
    exact (d_rect (P z) a (a.1,f o) (b.1,f o) b).trans (add_le_add
      (add_le_add (c z a.1 _ _ ha hf) (eq z a.1 b.1 o o ho ho hf hf).le)
      (c z b.1 _ _ hf hb))
  obtain ⟨q,lim⟩ := ultralimit U P bdd
  refine ⟨q,?_,?_⟩
  · intro j l x y
    refine tendsto_nhds_unique (lim ..) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs x,hs y,ht (f x),ht (f y)] with z hx hy hx' hy'
    exact (eq z j l x y hx hy hx' hy').symm
  · intro j x y
    apply le_of_tendsto (lim ..)
    filter_upwards [ht x,ht y] with z hx hy
    exact c z j x y hx hy

end Extend

end AtgCheck.Probe
