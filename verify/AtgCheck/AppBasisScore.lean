import AtgCheck.AppLogistic

/-! Greedy thresholds by exchanging one column in an optimal indexed
basis. The argument uses the nonzero coefficient of the entering
column directly, so it covers repeated and dependent columns. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def space (v : Columns K I R) (S : Finset I) := Submodule.span K (v '' (S : Set I))
def rank (v : Columns K I R) (S : Finset I) := Module.finrank K (space v S)
def Separates (w : I → ℝ) (S : Finset I) := ∀ i ∈ S, ∀ j ∉ S, w j < w i

variable [Fintype R]

def total (w : I → ℝ) (e : R → I) := ∑ r, w (e r)

structure Maximizes (v : Columns K I R) (w : I → ℝ) (e : R → I) : Prop where
  lin : LinearIndependent K (v ∘ e)
  best (f : R → I) : LinearIndependent K (v ∘ f) → total w f ≤ total w e

def high (e : R → I) (S : Finset I) := univ.filter fun r => e r ∈ S

variable {v : Columns K I R} {e : R → I} {S : Finset I} {w : I → ℝ}

def frameOf (li : LinearIndependent K (v ∘ e)) : Module.Basis R K (R → K) :=
  Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank' (by simp)).ge

@[simp] lemma frameOf_apply (li : LinearIndependent K (v ∘ e)) (r : R) :
    frameOf li r = v (e r) := Module.Basis.mk_apply ..

lemma exchange [LinearOrder R] (li : LinearIndependent K (v ∘ e)) (i : I) (r : R)
    (h : (frameOf li).repr (v i) r ≠ 0) :
    LinearIndependent K (v ∘ Function.update e r i) := by
  let c := (frameOf li).repr (v i)
  have eq (k : R) : (∑ j, c j • minor v e k j) = v i k := by
    simpa [c,minor,Finset.sum_apply] using congrFun ((frameOf li).sum_repr (v i)) k
  have t : minor v (Function.update e r i) =
      (minor v e).updateCol r (fun k => ∑ j, c j • minor v e k j) := by
    ext k j
    by_cases a : j = r
    · subst j
      rw [Matrix.updateCol_self,eq]
      simp [minor]
    simp [minor,a]
  rw [← minor_ne,t,Matrix.det_updateCol_sum]
  exact mul_ne_zero h ((minor_ne v e).mpr li)

lemma total_exchange [LinearOrder R] (w : I → ℝ) (e : R → I) (i : I) (r : R) :
    total w (Function.update e r i) = total w e + (w i - w (e r)) := by
  rw [total,total,← add_sum_erase _ _ (mem_univ r),
    ← add_sum_erase _ (fun j => w (e j)) (mem_univ r),Function.update_self]
  have t : ∑ j ∈ univ.erase r, w (Function.update e r i j) = ∑ j ∈ univ.erase r, w (e j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [t]
  ring

lemma Maximizes.high_span [LinearOrder R] (h : Maximizes v w e) (sep : Separates w S) :
    space (v ∘ e) (high e S) = space v S := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨e r,(mem_filter.mp hr).2,rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  have eq := (frameOf h.lin).sum_repr (v i)
  rw [← eq]
  apply Submodule.sum_mem
  intro r _
  by_cases hr : e r ∈ S
  · rw [frameOf_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩)
  have z : (frameOf h.lin).repr (v i) r = 0 := by
    by_contra bad
    have q := h.best _ (exchange h.lin i r bad)
    rw [total_exchange] at q
    exact (not_lt_of_ge q) (lt_add_of_pos_right _ (sub_pos.mpr (sep _ hi _ hr)))
  simp [z]

omit [Fintype R] in
lemma free_rank (u : Columns K R I) (li : LinearIndependent K u) (T : Finset R) :
    rank u T = T.card := by
  rw [rank,space,Set.image_eq_range]
  exact (finrank_span_eq_card (li.comp (fun r : T => r.val) Subtype.val_injective)).trans
    (Fintype.card_coe T)

theorem Maximizes.high_count [LinearOrder R] (h : Maximizes v w e) (sep : Separates w S) :
    (high e S).card = rank v S := by
  rw [← free_rank (v ∘ e) h.lin,rank,h.high_span sep,rank]

variable [Fintype I]

def bases (v : Columns K I R) := univ.filter (fun e : R → I => LinearIndependent K (v ∘ e))

lemma bases_ne (hv : spans v) : (bases v).Nonempty := by
  obtain ⟨_,e,_,li⟩ := has_basis _ hv
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,li⟩⟩

def optimum (v : Columns K I R) (hv : spans v) (w : I → ℝ) :=
  (bases v).sup' (bases_ne hv) (total w)

lemma attained_basis (hv : spans v) (w : I → ℝ) :
    ∃ e, Maximizes v w e ∧ optimum v hv w = total w e := by
  obtain ⟨e,he,g⟩ := exists_mem_eq_sup' (bases_ne hv) (total w)
  refine ⟨e,⟨(mem_filter.mp he).2,fun f hf => ?_⟩,g⟩
  exact (le_sup' (total w) (show f ∈ bases v from mem_filter.mpr ⟨mem_univ _,hf⟩)).trans_eq g

theorem adapt [LinearOrder R] (hv : spans v) (S : Finset I) :
    ∃ (u : Module.Basis R K (R → K)) (T : Finset R), space u T = space v S ∧ T.card = rank v S := by
  let t (i : I) : ℝ := if i ∈ S then 1 else 0
  have sep : Separates t S := by intro i hi j hj; simp [t,hi,hj]
  obtain ⟨e,h,_⟩ := attained_basis hv t
  refine ⟨frameOf h.lin,high e S,?_,h.high_count sep⟩
  rw [show (frameOf h.lin : Columns K R R) = v ∘ e from funext (frameOf_apply h.lin)]
  exact h.high_span sep

end AtgCheck.Scored
