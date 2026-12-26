import AtgCheck.RouteWindow

/-! The support of the sum at a slab has width at most τ+2η.
The spanning trees below permit arbitrarily many repeated cut points. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}

def Linked (p : Plane) (S : Set Plane) (cost : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (u v : E → Plane),
    (∀ c : Set Plane, (∀ j, u j ∈ c ↔ v j ∈ c) → ∀ x ∈ S, p ∈ c ↔ x ∈ c) ∧
    ∑ i, dist (u i) (v i) ≤ cost

variable {S T : Set Plane} {p q : Plane}

lemma Linked.base (hn : 0 ≤ x) (subset : ∀ r ∈ S, r = p) :
    Linked p S x := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun _ _ r hr => ?_,?_⟩
  · rw [subset r hr]
  simpa using hn

lemma Linked.insert (l : Linked q T y) (cost : dist p q + y ≤ x)
    (subset : ∀ r ∈ S, r = q ∨ r ∈ T) : Linked p S x := by
  obtain ⟨E,_,u,v,k,h⟩ := l
  refine ⟨Option E,inferInstance,fun e => Option.elim e p u,fun e => Option.elim e q v,
    fun c e r hr => ?_,?_⟩
  · have pq : p ∈ c ↔ q ∈ c := e none
    rcases subset r hr with rfl|t
    · exact pq
    exact pq.trans (k c (fun i => e (some i)) r t)
  rw [Fintype.sum_option]
  exact (add_le_add le_rfl h).trans cost

lemma Linked.width [Finite I] (l : Linked p S x)
    (m : Rates ℂ Plane) (hm : m.d = dist) (f : I → Plane) (hf : ∀ i, f i ∈ S) :
    m.width f ≤ x := by
  obtain ⟨E,_,u,v,h,k⟩ := l
  refine ((rates_rules m).width_le f u v ?_).trans ?_
  · intro c ec a b
    exact (h c ec _ (hf a)).symm.trans (h c ec _ (hf b))
  simpa only [hm] using k

lemma Linked.both {U : Set Plane} (l : Linked p S x) (r : Linked p T y)
    (cost : x+y ≤ z) (subset : U ⊆ S ∪ T) :
    Linked p U z := by
  obtain ⟨E,_,a,b,h,k⟩ := l
  obtain ⟨F,_,u,v,h',k'⟩ := r
  refine ⟨E ⊕ F,inferInstance,Sum.elim a u,Sum.elim b v,fun c e p hp => ?_,?_⟩
  · rcases subset hp with hl|hr
    · exact h c (fun i => e (.inl i)) p hl
    exact h' c (fun i => e (.inr i)) p hr
  rw [Fintype.sum_sum_type]
  exact (add_le_add k k').trans cost

lemma vertical (hη : 0 ≤ η) (x : ℝ) (r : Finset ℝ)
    (small : y ≤ 1) (bounds : ∀ z ∈ r, y ≤ z ∧ z ≤ 1) :
    Linked (pt η x y) (pt η x '' (r : Set ℝ)) (η*(1-y)) := by
  induction r using Finset.induction_on_min generalizing y with
  | empty =>
    apply Linked.base (mul_nonneg hη (sub_nonneg.mpr small))
    simp
  | insert a r ha ih =>
    obtain ⟨lo,hi⟩ := bounds a (by simp)
    have link := ih hi fun z hz => ⟨(ha _ hz).le,(bounds _ (mem_insert_of_mem hz)).2⟩
    apply link.insert
    · have e : dist (pt η x y) (pt η x a) = η*(a-y) := by
        rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hη (sub_nonneg.mpr lo)),sq]
        ring
      linarith only [e]
    rintro _ ⟨z,hz,rfl⟩
    rcases mem_insert.mp hz with rfl|hr
    · exact Or.inl rfl
    exact Or.inr ⟨_,hr,rfl⟩

lemma along_chord (h : x ≤ y) : dist (pt η x 0) (pt η y 0) = y-x := by
  rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr h),sq]
  ring

def interval (x : ℝ) (η : ℝ) := pt η x '' Set.Icc 0 1

/-- Any support on the two boundary lines, including empty or repeated sites. -/
theorem width [Fintype I] (f : I → Plane) (hη : 0 ≤ η) (lt : x ≤ y)
    (inside : ∀ i, f i ∈ interval x η ∪ interval y η)
    (m : Rates ℂ Plane) (hm : m.d = dist) :
    m.width f ≤ y-x+2*η := by
  choose t ht using show ∀ i, ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    (pt η x t = f i ∨ pt η y t = f i) from by
      intro i
      rcases inside i with ⟨a,ha,h⟩|⟨a,ha,h⟩
      · exact ⟨a,ha,.inl h⟩
      exact ⟨a,ha,.inr h⟩
  let r := univ.image t
  have bound : ∀ z ∈ r, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (ht i).1
  have a := vertical hη x r (by norm_num) bound
  have b := vertical hη y r (by norm_num) bound
  have e := b.insert (p:=pt η x 0) (S:=pt η y '' (r : Set ℝ))
    (x:=y-x+η) (by rw [along_chord lt];linarith) fun _ hz => Or.inr hz
  apply (a.both e (U:=Set.range f) (z:=y-x+2*η) (by linarith) ?_).width
    m hm f (fun i => Set.mem_range_self i)
  rintro _ ⟨i,rfl⟩
  have hi : t i ∈ r := mem_image_of_mem t (mem_univ i)
  exact Or.imp (fun h => ⟨_,hi,h⟩) (fun h => ⟨_,hi,h⟩) (ht i).2

end AtgCheck.Route
