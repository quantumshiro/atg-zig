import AtgCheck.AppScoredGreedy
import OAI.NumberTheory.Transcendence.TensorRate.Distance

/-! The transport bound and the unnormalized interval for repeated
blocks in B.2. The transport bound requires only a distance law. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

lemma bits_column (n : ℕ) : bits (Col n) = n := by
  rw [bits,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Nat.cast_pow,Real.logb_pow]
  norm_num [Real.logb,log_pos.ne']

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R]
  (v : Columns K I R) (r : Rates K E) (b : I → Pos E)

theorem transport_bound (hv : spans v) (a : E) (t : ℝ) (ht : ∀ i, (b i).2 ≤ t) (n : ℕ) :
    M v r b n ≤ n * (Real.log 2 * ∑ i, r.d (b i).1 a + Fintype.card R * t) := by
  obtain ⟨_,_,σ,_,_,p,h⟩ := r.big
  rw [M_along σ v r b h]
  let u := determinant (along σ v)
  let x i := (b i).1
  obtain ⟨k,hk,eq⟩ := best u p x (fun i => (b i).2)
    ((spanning _).mpr ((spans_along σ v).mpr hv)) n
  have z : p (object u (fun _ => a) n k) = 0 := by
    apply p.pure_cost
    exact Layout.At.pure (s := a) (fun _ _ e => congrArg _ (funext fun i => e i rfl))
  have hmove : p (object u x n k) - p (object u (fun _ => a) n k) ≤
      ∑ i, p.d (x i) a * bits (Col n) :=
    PlacementMetric.move_le p _ _ x (fun _ => a)
  simp only [z,sub_zero,h.d,bits_column,← sum_mul,x] at hmove
  have hscore : score (fun i => (b i).2) k ≤ t * ∑ i, (k i : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (Nat.cast_nonneg _)
  have hs : (∑ i, (k i : ℝ)) = (n:ℝ) * Fintype.card R := by
    exact_mod_cast degree_total _ hk
  rw [hs] at hscore
  refine eq.le.trans ((add_le_add (mul_le_mul_of_nonneg_left hmove log_pos.le) hscore).trans ?_)
  exact le_of_eq (by unfold Rates.d; ring)

lemma lower_mult (u : Seed K I) (p : Price K E) (x : I → E) (t : I → ℝ) (hu : u ≠ 0)
    (n : ℕ) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * maximum u p x t n ≤ maximum u p x t (j*n) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases l : j = 0
    · simp [l]
    rw [Nat.succ_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add_left (ih (Nat.pos_of_ne_zero l)) _).trans (lower_step u p x t hu _ _)

theorem block_window (hv : spans v) (n : ℕ) {j : ℕ} (hj : 0 < j) :
    j * M v r b n ≤ M v r b (j*n) ∧ M v r b (j*n) ≤
      j * (M v r b n + Fintype.card I * r.width (fun i => (b i).1) * Real.log (n+1)) := by
  obtain ⟨_,_,σ,_,_,p,h⟩ := r.big
  rw [M_along σ v r b h,Rates.width,← h.width]
  have g := (spanning _).mpr ((spans_along σ v).mpr hv)
  exact ⟨lower_mult _ _ _ _ g _ hj,upper_mult _ _ _ _ g _ _⟩

end AtgCheck.Scored
