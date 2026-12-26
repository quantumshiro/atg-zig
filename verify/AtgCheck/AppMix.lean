import AtgCheck.AppTransfer

/-! A local transvection has logarithmic overhead at fixed length
and preserves the limiting optimum. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

lemma log_error : Tendsto (fun n : ℕ => Real.log (n+1) / n) atTop (𝓝 0) := by
  have t := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Real.log_nonneg (by simp)) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change Real.log ((n:ℝ)+1) / n ≤ Real.log 2 / n + Real.log n / n
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← add_div,← Real.log_mul (by norm_num) (by positivity)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by positivity)

lemma defect_div [Fintype I] (p : Price K E) (x : I → E) :
    Tendsto (fun n : ℕ => defect p x n / n) atTop (𝓝 0) := by
  simpa [defect,mul_div_assoc] using log_error.const_mul (Fintype.card I * p.width x)

variable [LinearOrder I] (v : Columns K I R) {i j : I}

lemma undo_mix (h : i ≠ j) (c : K) : mix (mix v i j c) i j (-c) = v := by
  funext l
  by_cases h' : l = i
  · simp [mix,h',h.symm]
  simp [mix,h']

lemma span_mix (i j : I) (c : K) :
    Submodule.span K (Set.range (mix v i j c)) ≤ Submodule.span K (Set.range v) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,rfl⟩
  have t (l) : v l ∈ Submodule.span K (Set.range v) :=
    Submodule.subset_span (Set.mem_range_self l)
  by_cases h : l = i
  · simp only [mix,h,Function.update_self]
    exact Submodule.add_mem _ (t i) (Submodule.smul_mem _ c (t j))
  simp only [mix,Function.update_of_ne h]
  exact t l

lemma spans.transvect {v : Columns K I R} (hv : spans v) (h : i ≠ j) (c : K) :
    spans (mix v i j c) := by
  have g := span_mix (mix v i j c) i j (-c)
  rw [undo_mix v h,hv] at g
  exact top_unique g

variable [Fintype I] [Fintype R] [LinearOrder R] (p : Price K E) (b : I → Pos E)

lemma amount_mix (h : Front i j) (hb : b i = b j) (hv : spans v) (c : K) (n : ℕ) :
    amount (mix v i j c) p b n ≤ amount v p b n + defect p (fun l => (b l).1) n := by
  let x l := (b l).1
  let t l := (b l).2
  obtain ⟨k,hk,e⟩ := best _ p x t ((spanning _).mpr (hv.transvect h.lt.ne c)) n
  have supp : (slots x n).supp ⊆ Set.range x := by simpa using slots_supp x n
  have nz : tensorObj (slots x n) (∑ a, send v i j c k a) ≠ 0 := by
    rw [send_sum v h]; exact (live_object ..).mpr hk
  obtain ⟨a,ne,q⟩ := p.sum_hit (slots x n) (send v i j c k) x supp nz
  have r := send_res v (show x i = x j from congrArg Prod.fst hb) c k a
  have live := (live_object ..).mp (r.ne ne)
  have sc := send_score v h.lt.ne (show t i = t j from congrArg Prod.snd hb) c k a (Raw.obj_ne.mp ne)
  change p (tensorObj _ _) ≤ p (tensorObj _ _) + _ at q
  rw [send_sum v h] at q
  refine e.le.trans (le_trans ?_ (add_le_add_left (le_maximum _ p x t live) _))
  change _ ≤ _ + defect p x n
  rw [value,value,sc,← table_cost]
  have g := q.trans (add_le_add_left (p.res r) _)
  unfold object
  linarith only [mul_le_mul_of_nonneg_left g log_pos.le]

lemma front_le (h : Front i j) (hb : b i = b j) (hv : spans v) (c : K) :
    Φ (mix v i j c) p b ≤ Φ v p b := by
  have lim := (amount_limit v p b hv).add (defect_div p (fun l => (b l).1))
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto (amount_limit _ _ _ (hv.transvect h.lt.ne c)) lim
  filter_upwards with n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (amount_mix v p b h hb hv c n) (by positivity)

theorem front_eq (h : Front i j) (hb : b i = b j) (hv : spans v) (c : K) :
    Φ (mix v i j c) p b = Φ v p b := by
  have g := front_le _ p b h hb (hv.transvect h.lt.ne c) (-c)
  rw [undo_mix v h.lt.ne] at g
  exact le_antisymm (front_le v p b h hb hv c) g

end AtgCheck.Scored
