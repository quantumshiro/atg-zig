import AtgCheck.AppSpan

/-! Direct sums in independent target summands. Each summand
contributes exactly its dimension at every color. Consequently the
sign for crossing different summands is constant on active sheets. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype R] [LinearOrder R]
  (v : J → Columns K I R)

def balance (J R : Type) [LinearOrder J] [Fintype J] [Fintype R] (n : ℕ) : Bit :=
  let t : Col n := fun _ => (Fintype.card R : Bit)
  upper (fun _ _ : J => cross t t)

lemma direct_active (s : J → Sheet I n) :
    signed (determinant (block v)) (collect s) ≠ 0 ↔
      ∀ j, signed (determinant (v j)) (s j) ≠ 0 := by
  simp only [signed_ne,determinant_block,prod_ne_zero_iff,mem_univ,forall_const]
  exact forall_comm

lemma direct_cross (s : J → Sheet I n)
    (h : ∀ j, signed (determinant (v j)) (s j) ≠ 0) :
    braid (collect s) = (∑ j, braid (s j)) + balance J R n := by
  have e (j) : (∑ i, s j i) = fun _ => (Fintype.card R : Bit) := by
    funext a
    rw [Finset.sum_apply]
    change parity (row (s j) a) = _
    rw [← ExteriorCost.cast_hammingWeight,
      determinant_size (v j) ((signed_ne ..).mp (h j) a)]
  rw [braid,upper_lex]
  refine congrArg ((∑ j, braid (s j)) + ·) (ExteriorCost.upper_congr fun j l _ => ?_)
  simp only [collect,ofLex_toLex,← ExteriorCost.cross_sum_right,
    ← ExteriorCost.cross_sum_left,e]

lemma direct_signed (s : J → Sheet I n) :
    signed (determinant (block v)) (collect s) =
      (∏ j, signed (determinant (v j)) (s j)) * phase K (balance J R n) := by
  by_cases h : ∀ j, signed (determinant (v j)) (s j) ≠ 0
  · rw [signed,direct_cross v s h,phase_add,phase_sum]
    simp only [signed,prod_mul_distrib,determinant_block]
    rw [prod_comm (f := fun a j => determinant (v j) (group (row (collect s) a) j)),
      mul_right_comm]
    rfl
  rw [not_ne_iff.mp (fun nz => h ((direct_active ..).mp nz))]
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ j) (not_ne_iff.mp hj),zero_mul]

lemma direct_sector (k : J → Degree I) (s : J → Sheet I n) :
    sector (determinant (block v)) (collect k) (collect s) =
      (∏ j, sector (determinant (v j)) (k j) (s j)) * phase K (balance J R n) := by
  have e : degree (collect s) = collect k ↔ ∀ j, degree (s j) = k j :=
    ⟨fun t j => funext fun i => congrFun t (toLex (j,i)),
     fun t => funext fun l => congrFun (t (ofLex l).1) (ofLex l).2⟩
  by_cases h : ∀ j, degree (s j) = k j
  · simp only [sector,if_pos (e.mpr h),h,ite_true,direct_signed]
  rw [sector,if_neg (mt e.mp h)]
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ j) (by rw [sector,if_neg hj]),zero_mul]

lemma direct_live (k : J → Degree I) :
    Live (determinant (block v)) n (collect k) ↔ ∀ j, Live (determinant (v j)) n (k j) := by
  simp only [Live,Function.ne_iff,Pi.zero_apply]
  constructor
  · rintro ⟨s,g⟩ j
    refine ⟨group s j,fun bad => g ?_⟩
    exact (direct_sector v k (group s)).trans (by rw [prod_eq_zero (mem_univ j) bad,zero_mul])
  intro h
  choose s hs using h
  exact ⟨collect s,(direct_sector v k s).symm ▸
    (mul_ne_zero (prod_ne_zero_iff.mpr (fun j _ => hs j)) (phase_ne _))⟩

lemma block_spans (h : ∀ j, spans (v j)) : spans (block v) := by
  choose s hs using fun j => Function.ne_iff.mp ((spanning _).mpr (h j))
  apply (spanning _).mp
  refine Function.ne_iff.mpr ⟨collect s,?_⟩
  rw [determinant_block,group_collect,Pi.zero_apply]
  exact prod_ne_zero_iff.mpr (fun j _ => hs j)

end AtgCheck.Scored
