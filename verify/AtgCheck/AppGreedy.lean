import AtgCheck.AppThreshold

/-! The projection size is submodular. A sorted reading maximizes the
weighted sum among all readings, so the directional integrand is a
support function. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset MeasureTheory
variable {I C : Type} [Fintype I]

/-- Comparing layer sums suffices to compare arbitrary weighted sums,
including ties and negative heights. -/
theorem by_thresholds [Nonempty I] (u a b : I → ℝ)
    (tot : ∑ i, a i = ∑ i, b i)
    (h : ∀ t, ∑ i ∈ above u t, a i ≤ ∑ i ∈ above u t, b i) :
    ∑ i, a i * u i ≤ ∑ i, b i * u i := by
  obtain ⟨j,_,least⟩ := exists_min_image univ u univ_nonempty
  let v (i : I) (t : ℝ) := (Set.Ico (u j) (u i)).indicator (fun _ => b i - a i) t
  have vi (i : I) (_ : i ∈ univ) : Integrable (v i) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const measure_Ico_lt_top.ne
  have nonneg (t : ℝ) : 0 ≤ ∑ i, v i t := by
    by_cases le : u j ≤ t
    · simpa only [above,sum_filter,v,Set.indicator,Set.mem_Ico,le,true_and] using
        (show 0 ≤ ∑ i ∈ above u t, (b i - a i) from by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h t))
    simp [v,Set.indicator,le]
  have term (i) : (∫ t, v i t) = b i * u i - a i * u i - (b i - a i) * u j := by
    unfold v
    rw [integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr (least i (mem_univ _))),smul_eq_mul]
    ring
  have hn : 0 ≤ ∫ t, ∑ i, v i t := integral_nonneg nonneg
  rw [integral_finsetSum _ vi] at hn
  simp_rw [term] at hn
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,sum_sub_distrib,tot,sub_self,zero_mul,sub_zero] at hn
  exact sub_nonneg.mp hn

variable [AddCommGroup C] {A : I → Type} [∀ i, AddCommGroup (A i)]
  (f : ∀ i, C →+ A i) [Finite C]

omit [Fintype I] in
lemma increment_le {S T : Finset I} (h : S ⊆ T) (i : I) :
    bits (Increment f T i) ≤ bits (Increment f S i) := by
  have := inc_finite f S i
  have := inc_finite f T i
  apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
  apply Nat.cast_le.mpr
  exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (inc_antitone f h i))

omit [Fintype I] in
lemma increment (S : Finset I) (i : I) :
    cost f (insert i S) = cost f S + bits (Increment f S i) := by
  have := inc_finite f S i
  rw [cost,cost,bits,size_insert,Nat.cast_mul,
    Real.logb_mul (Nat.cast_ne_zero.mpr (size_pos f S).ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

omit [Fintype I] in
theorem submodular (S T : Finset I) :
    cost f (S ∪ T) + cost f (S ∩ T) ≤ cost f S + cost f T := by
  suffices ∀ U, cost f (S ∪ U) + cost f (S ∩ T) ≤ cost f S + cost f ((S ∩ T) ∪ U) by
    simpa [union_eq_right.mpr (show S ∩ T ⊆ T from inter_subset_right)] using this T
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [union_insert,union_insert,increment,increment]
    have st : (S ∩ T) ∪ U ⊆ S ∪ U := union_subset_union inter_subset_left (subset_refl _)
    linarith only [ih,increment_le f st i]

theorem budget {o : I → ℕ} (inj : Function.Injective o) (S : Finset I) :
    ∑ i ∈ S, weight f o i ≤ cost f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨j,hj,least⟩ := exists_max_image S o ne
      have st : S.erase j ⊆ before o j := by
        intro i hi
        obtain ⟨e,t⟩ := mem_erase.mp hi
        exact (before_mem _).mpr ((least i t).lt_of_ne (inj.ne e))
      have step := ih _ (erase_ssubset hj)
      have mono : weight f o j ≤ bits (Increment f (S.erase j) j) := increment_le f st j
      have e := increment f (S.erase j) j
      rw [insert_erase hj] at e
      rw [e,← sum_erase_add _ _ hj]
      exact add_le_add step mono
    simp [not_nonempty_iff_eq_empty.mp ne,cost,size_empty]

theorem greedy_max [Nonempty I] (sep : Separates f) {o : I → ℕ}
    (inj : Function.Injective o) (u : I → ℝ) :
    bill f o u ≤ greedy f u := by
  apply by_thresholds u
  · rw [total f sep inj,total f sep (order_orders _).inj]
  intro t
  rw [← prefix_sum f (order_orders u).inj (above_initial (order_orders u) t)]
  exact budget f inj _

end AtgCheck.Abelian
