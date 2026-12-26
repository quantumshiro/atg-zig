import AtgCheck.AppSubmodular
import OAI.NumberTheory.Transcendence.TensorRate.Recession
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs

/-! Translation and monotonicity on a whole Euclidean flat. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I]

lemma object_map (u : Seed K I) (x : I → X) (f : X → Y) (k : Degree I) :
    Obj.map f (object u x n k) = object u (f ∘ x) n k := by
  rw [object,← tensorObj_map]
  refine tensorObj_equiv (Equiv.refl _) ?_ (fun _ => rfl)
  intro a s t h i e
  exact h (x i) e.symm i rfl

lemma object_place (u : Seed K I) (x : I → E) (k : Degree I) :
    Obj.map x (object u id n k) = object u x n k := object_map u id x k

variable [Fintype R] [LinearOrder R]
  (v : Columns K I R) (p : Price K E) (b : I → Pos E)

lemma modify (q : Price K E) (a : I → Pos E) (hv : spans v)
    (h : ∀ n k, Live (determinant v) n k → award v p b n k ≤ award v q a n k) :
    Φ v p b ≤ Φ v q a := by
  apply le_of_tendsto_of_tendsto (amount_limit v p b hv) (amount_limit v q a hv)
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨k,hk,e⟩ := best _ p (fun i => (b i).1) (fun i => (b i).2) ((spanning _).mpr hv) n
  exact e.le.trans ((h n k hk).trans (le_maximum _ _ _ _ hk))

theorem price_mono (q : Price K E) (hv : spans v) (h : ∀ x, p x ≤ q x) : Φ v p b ≤ Φ v q b :=
  modify v p b q b hv fun _ _ _ => add_le_add_left (mul_le_mul_of_nonneg_left (h _) log_pos.le) _

theorem score_mono (a : I → Pos E) (hv : spans v)
    (hx : ∀ i, (b i).1 = (a i).1) (ht : ∀ i, (b i).2 ≤ (a i).2) : Φ v p b ≤ Φ v p a := by
  refine modify v p b p a hv fun n k _ => ?_
  simp only [award,value,hx]
  exact add_le_add_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (ht i) (Nat.cast_nonneg (k i))) _

lemma award_upper (hv : spans v) {k : Degree I} (hn : 0 < n) (hk : Live (determinant v) n k) :
    award v p b n k ≤ (n:ℝ) * Φ v p b :=
  (le_maximum _ p _ _ hk).trans (sub_nonneg.mp
    (finite_error _ p _ _ ((spanning _).mpr hv) hn).1)

lemma limit_upper (hv : spans v) {L : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ k, Live (determinant v) n k → award v p b n k ≤ (n:ℝ) * L) :
    Φ v p b ≤ L := by
  apply le_of_tendsto (amount_limit v p b hv)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨k,hk,e⟩ := best _ p (fun i => (b i).1) (fun i => (b i).2) ((spanning _).mpr hv) n
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact e.le.trans (h _ hn _ hk)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : PriceHull := PriceHull.holds

lemma award_shift {k : Degree I} (hv : Live (determinant v) n k)
    (hp : p.d = dist) (y : Pos E) :
    award v p (fun i => b i + y) n k =
      award v p b n k + (n:ℝ) * (Fintype.card R * y.2) := by
  let x i := (b i).1
  let f (a : E) := a + y.1
  have e : p (object (determinant v) (f ∘ x) n k) = p (object (determinant v) x n k) := by
    rw [← object_map]
    exact Expand.add hp _ _
  have s : (∑ i, (k i : ℝ)) = (n:ℝ) * Fintype.card R := by
    exact_mod_cast degree_total v hv
  change value _ p (f ∘ x) _ n _ = _
  rw [value,e]
  simp only [award,value,score,Prod.snd_add,add_mul,sum_add_distrib,← mul_sum,s,x]
  ring

lemma shift_le (hv : spans v) (hp : p.d = dist) (y : Pos E) :
    Φ v p (fun i => b i + y) ≤ Φ v p b + Fintype.card R * y.2 := by
  refine limit_upper _ _ _ hv fun n hn k hk => ?_
  rw [award_shift _ _ _ hk hp,mul_add]
  exact add_le_add_left (award_upper _ _ _ hv hn hk) _

theorem shift (hv : spans v) (hp : p.d = dist) (y : Pos E) :
    Φ v p (fun i => b i + y) = Φ v p b + Fintype.card R * y.2 := by
  have h := shift_le v p (fun i => b i + y) hv hp (-y)
  simp only [add_neg_cancel_right,Prod.snd_neg,mul_neg] at h
  exact le_antisymm (shift_le _ _ _ hv hp y) (by linarith)

end AtgCheck.Scored
