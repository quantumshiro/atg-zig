import AtgCheck.AppColorSplit

/-! The first n colors determine a table of local degrees. For a fixed
total degree the remaining table is then forced. This gives a sharp
one-block cost for splitting off n colors, independent of the rest. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

lemma log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable [Fintype I]

def defect (p : Price K E) (x : I → E) (n : ℕ) :=
  Fintype.card I * p.width x * Real.log (n+1)

lemma defect_nonneg (p : Price K E) (x : I → E) (n : ℕ) : 0 ≤ defect p x n :=
  mul_nonneg (mul_nonneg (by positivity) (p.width_nonneg _)) (Real.log_nonneg (by simp))

lemma table_cost (p : Price K E) (x : I → E) (n : ℕ) :
    Real.log 2 * (p.width x * bits (Bounds I n)) = defect p x n := by
  rw [bits,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Real.logb_pow,Real.logb,defect]
  push_cast
  field_simp [log_pos.ne']

variable [LinearOrder I] (u : Seed K I)

def part (n m : ℕ) (h : Degree I) (b : Bounds I n) (s : Sheet I (n+m)) :=
  if asBounds (left n m s) = b then sector u h s else 0

lemma part_sum (h : Degree I) :
    (∑ b, part u n m h b) = sector u h := by
  funext s
  simp [part]

lemma part_split (h : Degree I) (b : Bounds I n) (nz : part u n m h b ≠ 0) :
    ∃ k l, h = k+l ∧ Live u n k ∧ Live u m l ∧ part u n m h b = split u n m k l := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp nz
  simp only [Pi.zero_apply,part,ne_eq,ite_eq_right_iff,not_forall] at hs
  obtain ⟨e,hv⟩ := hs
  subst b
  obtain ⟨rfl,hw⟩ := (sector_ne ..).mp hv
  let k := degree (left n m s)
  let l := degree (right n m s)
  refine ⟨k,l,degree_parts _,?_,?_,?_⟩
  · exact (live_iff ..).mpr ⟨left n m s,rfl,fun i => hw (i.castAdd m)⟩
  · exact (live_iff ..).mpr ⟨right n m s,rfl,fun i => hw (i.natAdd n)⟩
  funext y
  by_cases a : asBounds (left n m y) = asBounds (left n m s)
  · have d : degree (left n m y) = k := congrArg lift a
    have t : degree y = degree s ↔ degree (right n m y) = l := by
      rw [degree_parts y,degree_parts s,d]
      constructor
      · exact fun h => funext fun i => Nat.add_left_cancel (congrFun h i)
      exact congrArg (k + ·)
    simp [part,a,sector,t,split,d]
  have d : degree (left n m y) ≠ k := fun h =>
    a (funext fun i => Fin.ext (congrFun h i))
  simp [part,a,split,d]

variable (p : Price K E) (x : I → E) (t : I → ℝ)

lemma lower_step (hu : u ≠ 0) (n m : ℕ) :
    maximum u p x t n + maximum u p x t m ≤ maximum u p x t (n+m) := by
  obtain ⟨k,hk,e⟩ := best u p x t hu n
  obtain ⟨l,hl,d⟩ := best u p x t hu m
  rw [e,d]
  refine le_trans ?_ (le_maximum u p x t (live_add u hk hl))
  have q := p.res (split_res (n := n) (m := m) u x k l)
  rw [split_price,p.mul ((live_object ..).mpr hk) ((live_object ..).mpr hl)] at q
  unfold value
  rw [score_add]
  linarith only [mul_le_mul_of_nonneg_left q log_pos.le]

lemma upper_step (hu : u ≠ 0) (n m : ℕ) :
    maximum u p x t (n+m) ≤ maximum u p x t n + maximum u p x t m + defect p x n := by
  obtain ⟨d,hd,e⟩ := best u p x t hu (n+m)
  have supp : (slots x (n+m)).supp ⊆ Set.range x := by
    simpa using slots_supp x (n+m)
  have nz : tensorObj (slots x (n+m)) (∑ b, part u n m d b) ≠ 0 := by
    rw [part_sum]; exact (live_object ..).mpr hd
  obtain ⟨b,ne,q⟩ := p.sum_hit (slots x (n+m)) (part u n m d) x supp nz
  obtain ⟨k,l,rfl,hk,hl,eq⟩ := part_split u d b (Raw.obj_ne.mp ne)
  change p (tensorObj _ _) ≤ p (tensorObj _ _) + _ at q
  rw [part_sum,eq,split_price,p.mul ((live_object ..).mpr hk) ((live_object ..).mpr hl)] at q
  rw [e]
  apply le_trans _ (add_le_add_left (add_le_add (le_maximum u p x t hk) (le_maximum u p x t hl)) _)
  unfold value object
  rw [score_add,← table_cost]
  linarith only [mul_le_mul_of_nonneg_left q log_pos.le]

end AtgCheck.Scored
