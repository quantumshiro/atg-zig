import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AtgCheck.AppOrders

/-! The two one-sided ordered sums add to the cut integral. Counting one
half-open interval per symbol also covers tied projections. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

open MeasureTheory
variable [Fintype I] [Nonempty I] [Finite C]

theorem integrated (sep : Separates f) {u : I → ℝ} {o p : I → ℕ}
    (ho : Orders u o) (hp : Orders (-u) p) :
    Integrable (level f u) ∧ (∫ t, level f u t) = bill f o u + bill f p (-u) := by
  obtain ⟨j,_,least⟩ := exists_min_image univ u univ_nonempty
  let z (i : I) (t : ℝ) := (Set.Ico (u j) (u i)).indicator (fun _ => weight f o i - weight f p i) t
  have zi (i : I) (_ : i ∈ univ) : Integrable (z i) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const measure_Ico_lt_top.ne
  have ze : level f u = fun t => ∑ i, z i t := by
    funext t
    rw [level_eq f sep ho hp t]
    by_cases h : u j ≤ t
    · simp only [above,sum_filter,z,Set.indicator,Set.mem_Ico,h,true_and]
    have full : above u t = univ := by
      apply eq_univ_of_forall
      exact fun i => mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h |>.trans_le (least i (mem_univ _))⟩
    simp only [full,sum_sub_distrib,total f sep ho.inj,total f sep hp.inj,sub_self,
      z,Set.indicator,Set.mem_Ico,h,false_and,if_false,sum_const_zero]
  rw [ze]
  refine ⟨integrable_finsetSum _ zi,?_⟩
  rw [integral_finsetSum _ zi]
  have term (i : I) :
      (∫ t, z i t) = (weight f o i * u i + weight f p i * (-u i))
        - (weight f o i - weight f p i) * u j := by
    unfold z
    rw [integral_indicator_const _ measurableSet_Ico,
      Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr (least i (mem_univ _))),smul_eq_mul]
    ring
  simp_rw [term]
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, total f sep ho.inj, total f sep hp.inj,
    sub_self,zero_mul,sub_zero,sum_add_distrib]
  rfl

theorem greedy_independent (sep : Separates f) {u : I → ℝ} {o : I → ℕ}
    (ord : Orders u o) : greedy f u = bill f o u := by
  exact add_right_cancel ((integrated f sep (order_orders u) (order_orders (-u))).2.symm.trans
    (integrated f sep ord (order_orders (-u))).2)

theorem cut_integral (sep : Separates f) (u : I → ℝ) :
    Integrable (level f u) ∧ (∫ t, level f u t) = greedy f u + greedy f (-u) :=
  integrated f sep (order_orders _) (order_orders _)

end AtgCheck.Abelian
