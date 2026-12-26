import AtgCheck.AppTriangular

/-! Lemma B.3, submodularity on labeled lists. Erased labels are
represented by zero columns. The intersection is required to span. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def shear (R K : Type) [Field K] : (Twice R → K) ≃ₗ[K] Twice R → K where
  toFun x := both (group x false + group x true) (group x true)
  invFun x := both (group x false - group x true) (group x true)
  left_inv x := by
    funext l
    obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
    cases b <;> simp [group]
  right_inv x := by
    funext l
    obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
    cases b <;> simp [group]
  map_add' x y := by
    funext l
    obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
    cases b <;> simp [group,add_add_add_comm]
  map_smul' c x := by
    funext l
    obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
    cases b <;> simp [group,mul_add]

variable (v w : Columns K I R)

lemma shear_left (i : I) : (shear R K ∘ block (two v w)) (toLex (false,i)) = both (v i) 0 := by
  rw [← lower_zero]
  funext l
  obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
  cases b <;> simp [shear,lower,group]

lemma shear_right (i : I) : (shear R K ∘ block (two v w)) (toLex (true,i)) = both (w i) (w i) := by
  rw [← lower_zero]
  funext l
  obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
  cases b <;> simp [shear,lower,group]

lemma both_zero : both (0 : R → K) 0 = 0 := by
  funext l
  rcases l with ⟨a,r⟩
  cases a <;> rfl

lemma restore (z : R → K) : both z z - both z 0 = both 0 z := by
  funext l
  obtain ⟨⟨b,r⟩,rfl⟩ := toLex.surjective l
  cases b <;> simp

variable [LinearOrder I]

def select (A : Finset I) : Columns K I R := fun i => if i ∈ A then v i else 0

lemma spans.enlarge {v : Columns K I R} {A B : Finset I} (h : spans (select v A))
    (e : A ⊆ B) : spans (select v B) := by
  refine top_unique (h.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ A
  · rw [show select v A i = select v B i by simp [select,hi,e hi]]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [show select v A i = 0 by simp [select,hi]]
  exact Submodule.zero_mem _

variable (b : I → Pos E) (A B : Finset I)

lemma shear_fibers (l : Twice I) :
    lower (select v (A ∪ B)) (select v (A ∩ B)) (select v (B \ A)) l ∈
      fiber (shear R K ∘ block (two (select v A) (select v B))) (both b b) (both b b l) := by
  obtain ⟨⟨q,i⟩,rfl⟩ := toLex.surjective l
  let U := fiber (shear R K ∘ block (two (select v A) (select v B))) (both b b) (b i)
  have a : both (select v A i) 0 ∈ U := by
    rw [← shear_left (select v A) (select v B) i]
    exact fiber_mem _ _ (toLex (false,i))
  have t : both (select v B i) (select v B i) ∈ U := by
    rw [← shear_right (select v A) (select v B) i]
    exact fiber_mem _ _ (toLex (true,i))
  cases q with
  | false =>
    change both (select v (A ∪ B) i) (select v (B \ A) i) ∈ U
    by_cases h : i ∈ A
    · simpa [select,h] using a
    simpa [select,h] using t
  | true =>
    change both 0 (select v (A ∩ B) i) ∈ U
    by_cases h : i ∈ A ∩ B
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      simp only [select,if_pos h₁,if_pos h₂,if_pos h] at a t ⊢
      rw [← restore]
      exact U.sub_mem t a
    rw [select,if_neg h,both_zero]
    exact U.zero_mem

variable [Fintype I] [Fintype R] [LinearOrder R]

theorem submodular (p : Price K E) (h : spans (select v (A ∩ B))) :
    Φ (select v (A ∪ B)) p b + Φ (select v (A ∩ B)) p b ≤
      Φ (select v A) p b + Φ (select v B) p b := by
  have ha := h.enlarge inter_subset_left
  have hb := h.enlarge inter_subset_right
  have hu := ha.enlarge (subset_union_left (s₂ := B))
  have g := two_spans _ _ ha hb
  rw [← two_sum _ _ _ _ _ ha hb,← frame _ _ _ (shear R K) g]
  exact (triangular _ _ (select v (B \ A)) p b b hu h).trans
    (fiber_le _ _ _ _ (lower_spans _ _ _ hu h) _ (shear_fibers v b A B))

end AtgCheck.Scored
