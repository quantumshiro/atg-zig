import AtgCheck.AppZeroList

/-! One color of the span rule. We temporarily move the sheared pair
to the front. If exactly the first slot is selected, replacing it
by the second preserves the order of every selected column. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

structure Front [LinearOrder I] (i j : I) : Prop where
  lt : i < j
  rest : ∀ l, l ≠ i → l ≠ j → j < l

def mix [DecidableEq I] (v : Columns K I R) (i j : I) (c : K) :=
  Function.update v i (v i + c • v j)

variable [Fintype I] [LinearOrder I] {i j : I}

lemma swap_zero (h : Front i j) {s : Row I} (hj : s j = 0) :
    inversions (Equiv.swap i j) s = 0 := by
  apply Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0) ?_)
  · simp [upper]
  intro l m hm
  by_cases a : l = j
  · simp [a,hj]
  by_cases b : m = j
  · simp [b,hj]
  have e : m ≠ i := by
    rintro rfl
    exact (h.lt.trans (h.rest l hm.ne a)).not_gt hm
  have t : Equiv.swap i j l < m := by
    by_cases k : l = i
    · rw [k,Equiv.swap_apply_left]
      exact h.rest m e b
    rw [Equiv.swap_apply_of_ne_of_ne k a]
    exact hm
  simp [revBit,Equiv.swap_apply_of_ne_of_ne e b,t.not_gt]

variable [Fintype R] [LinearOrder R] (v : Columns K I R)

lemma swap_clean (h : Front i j) {s : Row I} (hj : s j = 0) :
    determinant (v ∘ Equiv.swap i j) s = determinant v (s ∘ Equiv.swap i j) := by
  have t : Relabel (Equiv.swap i j) s (s ∘ Equiv.swap i j) :=
    ⟨(Equiv.swap i j).injective,fun _ => by simp,fun l bad => (bad
      ((Equiv.swap i j).surjective l)).elim⟩
  rw [relabel_det v t,swap_zero h hj,phase_zero,one_mul]

omit [Fintype I] [Fintype R] in
lemma move_minor (e : R → I) (he : Function.Injective e) (r : R) (j : I) (c : K) :
    minor (mix v (e r) j c) e = (minor v e).updateCol r (v (e r) + c • v j) := by
  ext a b
  simp [minor,mix,Function.update_apply,Matrix.updateCol_apply,he.eq_iff]
  split <;> rfl

omit [Fintype I] [Fintype R] [Field K] in
lemma swap_minor {e : R → I} {s : Row I} (he : Picks e s) (r : R) (hj : s j = 0) :
    (minor v e).updateCol r (v j) = minor (v ∘ Equiv.swap (e r) j) e := by
  ext a b
  by_cases h : b = r
  · simp [h,minor]
  have t : e b ≠ j := fun h => zero_ne_one (hj.symm.trans (h ▸ he.on b))
  simp [minor,h,Equiv.swap_apply_of_ne_of_ne (he.inj.ne h) t]

lemma transfer_minor (h : Front i j) (c : K) (s : Row I) :
    determinant (mix v i j c) s = determinant v s +
      (if s i = 1 ∧ s j = 0 then c else 0) * determinant v (s ∘ Equiv.swap i j) := by
  by_cases ex : ∃ e : R → I, Picks e s
  · obtain ⟨e,he⟩ := ex
    by_cases hi : s i = 1
    · obtain ⟨r,rfl⟩ := (he.hit i).mp hi
      rw [determinant_eq _ he,determinant_eq v he,move_minor v e he.inj]
      rcases ExteriorCost.cases_bit (s j) with hj|hj
      · have eq : (minor v e).updateCol r (v (e r)) = minor v e := by
          ext a b
          by_cases t : b = r <;> simp [minor,t]
        rw [if_pos ⟨hi,hj⟩,Matrix.det_updateCol_add,Matrix.det_updateCol_smul,eq,
          swap_minor v he r hj,← swap_clean v h hj,determinant_eq _ he]
        ring
      obtain ⟨q,rfl⟩ := (he.hit j).mp hj
      have t : r ≠ q := fun eq => h.lt.ne (congrArg e eq)
      simp only [he.on,one_ne_zero,and_false,ite_false,zero_mul,add_zero]
      rw [show (v (e r) + c • v (e q)) = fun k =>
          minor v e k r + c • minor v e k q from rfl,
        Matrix.det_updateCol_add_smul_self _ t]
    have eq : minor (mix v i j c) e = minor v e := by
      ext a b
      have t : e b ≠ i := fun h => hi ((congrArg s h).symm.trans (he.on b))
      simp [mix,minor,t]
    simp [hi,determinant_eq _ he,eq]
  have zero : ∀ w : Columns K I R, determinant w s = 0 := fun _ => dif_neg ex
  by_cases hj : s j = 0
  · rw [← swap_clean v h hj,zero,zero,zero,mul_zero,add_zero]
  simp [hj,zero]

end AtgCheck.Scored
