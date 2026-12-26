import AtgCheck.AppReorder

/-! Lemma B.3, span rule. Add a whole list of indexed columns in
the existing spans, starting with zero columns and using transvections. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def join (u : I → X) (v : J → X) : I ⊕ₗ J → X := Sum.elim u v ∘ ofLex

@[simp] lemma join_inl (u : I → X) (v : J → X) (i) : join u v (Sum.inlₗ i) = u i := rfl
@[simp] lemma join_inr (u : I → X) (v : J → X) (j) : join u v (Sum.inrₗ j) = v j := rfl

lemma span_left {v : Columns K I R} (hv : spans v) (w : Columns K J R) :
    spans (join v w) := spans.of_comp Sum.inlₗ hv

lemma span_right (v : Columns K I R) {w : Columns K J R} (hw : spans w) :
    spans (join v w) := spans.of_comp Sum.inrₗ hw

variable (v : Columns K I R) (p : Price K E) (a : I → Pos E) (b : J → Pos E)

def fiber (x : Pos E) := Submodule.span K (v '' {i | a i = x})

lemma fiber_mem (i : I) : v i ∈ fiber v a (a i) :=
  Submodule.subset_span ⟨i,rfl,rfl⟩

lemma fiber_contains {x : Pos E} {i : I} (h : a i = x) : v i ∈ fiber v a x :=
  h ▸ fiber_mem v a i

lemma fiber_span {x : Pos E} :
    fiber v a x ≤ Submodule.span K (Set.range v) := Submodule.span_mono (Set.image_subset_range _ _)

lemma spans.fibers {v : Columns K I R} {a : I → Pos E} {w : Columns K J R} {b : J → Pos E}
    (hv : spans v) (h : ∀ i, v i ∈ fiber w b (a i)) : spans w := by
  refine top_unique (hv.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨i,rfl⟩
  exact fiber_span w b (h i)

variable [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype R] [LinearOrder R]

lemma join_zero (hv : spans v) :
    Φ (join v (0 : Columns K J R)) p (join a b) = Φ v p a := by
  symm
  refine remove_zeros (join v (0 : Columns K J R)) p (join a b) (f := Sum.inlₗ)
    (fun _ _ h => Sum.inl.inj (congrArg ofLex h)) hv ?_
  intro l hl
  obtain ⟨k,rfl⟩ := toLex.surjective l
  cases k with
  | inl i => exact (hl ⟨i,rfl⟩).elim
  | inr => rfl

lemma add_one (hv : spans v) (j : J) (z : R → K) (hz : z ∈ fiber v a (b j)) :
    ∀ w : Columns K J R, Φ (join v (Function.update w j (w j + z))) p (join a b) =
      Φ (join v w) p (join a b) := by
  induction hz using Submodule.closure_induction with
  | zero => intro w; simp
  | add x y _ _ hx hy =>
    intro w
    have t := (hy (Function.update w j (w j + x))).trans (hx w)
    simpa only [Function.update_self,Function.update_idem,add_assoc] using t
  | smul_mem c z hz =>
    intro w
    obtain ⟨i,hi,rfl⟩ := hz
    have e : (Sum.inrₗ j : I ⊕ₗ J) ≠ Sum.inlₗ i := (Sum.Lex.inl_lt_inr i j).ne'
    have t := transvection _ p (join a b) e (Eq.symm hi) (span_left hv w) c
    have eq : mix (join v w) (Sum.inrₗ j) (Sum.inlₗ i) c =
        join v (Function.update w j (w j + c • v i)) := by
      funext l
      obtain ⟨k,rfl⟩ := toLex.surjective l
      cases k with
      | inl l =>
        have ne := (Sum.Lex.inl_lt_inr l j).ne
        rw [mix,Function.update_of_ne ne]
        rfl
      | inr l =>
        by_cases h : l = j
        · subst l
          rw [mix,Function.update_self]
          exact (Function.update_self j _ w).symm
        have ne : (Sum.inrₗ l : I ⊕ₗ J) ≠ Sum.inrₗ j := fun e => h (Sum.inr.inj (congrArg ofLex e))
        rw [mix,Function.update_of_ne ne]
        exact (Function.update_of_ne h _ w).symm
    erw [eq] at t
    exact t

theorem add_spanned (hv : spans v) (w : Columns K J R) (h : ∀ j, w j ∈ fiber v a (b j)) :
    Φ (join v w) p (join a b) = Φ v p a := by
  let u (s : Finset J) (j : J) := if j ∈ s then w j else 0
  have t (s : Finset J) : Φ (join v (u s)) p (join a b) = Φ v p a := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show u ∅ = 0 by ext; simp [u]]
      exact join_zero _ _ _ _ hv
    | insert j s hj ih =>
      have eq : u (insert j s) = Function.update (u s) j (u s j + w j) := by
        funext l
        by_cases e : l = j <;> simp [e,u,hj]
      rw [eq,add_one _ _ _ _ hv j _ (h j),ih]
  simpa [u] using t univ

theorem fiber_le (hv : spans v) (w : Columns K J R) (h : ∀ i, v i ∈ fiber w b (a i)) :
    Φ v p a ≤ Φ w p b := by
  rw [← add_spanned w p b a (hv.fibers h) v h]
  exact sublist (join w v) p (join b a) (f := Sum.inrₗ) (fun _ _ t => Sum.inr.inj (congrArg ofLex t)) hv

theorem fiber_eq (hv : spans v) (w : Columns K J R)
    (h : ∀ i, v i ∈ fiber w b (a i)) (g : ∀ j, w j ∈ fiber v a (b j)) :
    Φ v p a = Φ w p b :=
  le_antisymm (fiber_le _ _ _ _ hv w h) (fiber_le _ _ _ _ (hv.fibers h) v g)

end AtgCheck.Scored
