import AtgCheck.AppPairPrice

/-! Binomial partition function and the two-site soft maximum in
natural units. The finite correction here is only log(n+1). -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

open Real (exp log)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Price K E)

omit [NormedSpace ℝ E] in
lemma pair_award (hp : p.d = dist) (x : E) (t : ℝ) (a : Level n) :
    award (ones K Bool) p (two 0 (x,t)) n (pair_key a) =
      ‖x‖ * log (n.choose a.val) + t * a.val := by
  have e : (fun i => (two (0 : Pos E) (x,t) i).1) = two 0 x := by
    funext i; cases i <;> rfl
  rw [award,value,e,pair_price,hp,dist_zero_left,score,Fintype.sum_bool]
  simp [pair_key]

def softplus (t : ℝ) := log (1 + exp t)

omit [NormedSpace ℝ E] in
lemma binomial (hp : p.d = dist) {x : E} (hx : ‖x‖ = 1) (t : ℝ) (n : ℕ) :
    ∑ a : Level n, exp (award (ones K Bool) p (two 0 (x,t)) n (pair_key a)) =
      exp (n * softplus t) := by
  have e (a : Level n) : exp (award (ones K Bool) p (two 0 (x,t)) n (pair_key a)) =
      (n.choose a.val : ℝ) * exp t ^ a.val := by
    rw [pair_award p hp,hx,one_mul,Real.exp_add,Real.exp_log,mul_comm t,Real.exp_nat_mul]
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ a.isLt)
  simp only [e,Real.exp_nat_mul,softplus,Real.exp_log (by positivity : 0 < 1 + exp t)]
  rw [add_comm (1:ℝ),add_pow,← Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

omit [NormedSpace ℝ E] in
lemma softplus_window (hp : p.d = dist) {x : E} (hx : ‖x‖ = 1) (t : ℝ) (n : ℕ) :
    let m := amount (ones K Bool) p (two 0 (x,t)) n
    m ≤ n * softplus t ∧ n * softplus t ≤ m + log (n+1) := by
  let b : Bool → Pos E := two 0 (x,t)
  let u := ones K Bool
  let m := amount u p b n
  let f (a : Level n) := award u p b n (pair_key a)
  have upper (a : Level n) : f a ≤ m := le_maximum _ p _ _ (pair_live a)
  obtain ⟨k,hk,e⟩ := best _ p (fun i => (b i).1) (fun i => (b i).2)
    ((spanning _).mpr (ones_span K Bool)) n
  obtain ⟨a,rfl⟩ := pair_levels hk
  have e' : m = f a := e
  have g : ∑ i, exp (f i) = exp (n * softplus t) := binomial p hp hx t n
  constructor
  · change m ≤ _
    rw [e',← Real.exp_le_exp,← g]
    exact single_le_sum (f := fun a => exp (f a)) (fun a _ => (Real.exp_pos _).le) (mem_univ _)
  change _ ≤ m + _
  rw [← Real.exp_le_exp,← g,Real.exp_add,Real.exp_log (by positivity : (0:ℝ)<n+1)]
  have l := sum_le_sum (s := univ) (fun i _ => Real.exp_le_exp.mpr (upper i))
  simpa [Level,mul_comm] using l

omit [NormedSpace ℝ E] in
theorem scalar_unit (hp : p.d = dist) {x : E} (hx : ‖x‖ = 1) (t : ℝ) :
    scalar p {0,(x,t)} = softplus t := by
  rw [pair]
  have lim := amount_limit (ones K Bool) p (two 0 (x,t)) (ones_span K Bool)
  apply le_antisymm
  · apply le_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (softplus_window p hp hx t n).1
  have u := lim.add log_error
  rw [add_zero] at u
  apply ge_of_tendsto u
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← add_div,le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact (softplus_window p hp hx t n).2

theorem scalar_vertical (hp : Conic p) (t : ℝ) :
    scalar p {0,(0,t)} = max 0 t := by
  apply le_antisymm
  · rw [pair]
    refine limit_upper _ _ _ (ones_span K Bool) fun n _ k hk => ?_
    obtain ⟨a,rfl⟩ := pair_levels hk
    rw [pair_award _ hp.dist_eq,norm_zero,zero_mul,zero_add,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) t) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ a.isLt) (le_max_left _ _))
  have h (b : Pos E) (hb : b ∈ ({0,(0,t)} : Finset (Pos E))) : b.2 ≤ scalar p {0,(0,t)} :=
    (scalar_point p hp b).ge.trans (scalar_mono _ (singleton_nonempty _) (singleton_subset_iff.mpr hb))
  exact max_le (h 0 (by simp)) (h (0,t) (by simp))

def stopLoss (x : E) (t : ℝ) :=
  if x = 0 then max 0 t else ‖x‖ * softplus (t / ‖x‖)

theorem scalar_stop (hp : Conic p) (x : E) (t : ℝ) :
    scalar p {0,(x,t)} = stopLoss x t := by
  by_cases h : x = 0
  · simp [h,stopLoss,scalar_vertical p hp]
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,h]
  have e : ‖x‖ • (u,t / ‖x‖) = (x,t) := by
    ext <;> simp [u,smul_inv_smul₀,(norm_ne_zero_iff.mpr h)]
    field_simp [norm_ne_zero_iff.mpr h]
  have eq := scalar_scale p hp 0 (u,t / ‖x‖) (norm_nonneg x)
  rw [smul_zero,e,scalar_unit p hp.dist_eq hu] at eq
  exact eq.trans (if_neg h).symm

theorem pair_formula (hp : Conic p) (a b : Pos E) :
    scalar p {a,b} = a.2 + stopLoss (b.1-a.1) (b.2-a.2) := by
  have t := scalar_shift p hp.dist_eq 0 (b-a) a
  rw [zero_add,sub_add_cancel] at t
  rw [t,add_comm,← scalar_stop p hp]
  rfl

end AtgCheck.Scored
