import AtgCheck.OptimalFlux
import AtgCheck.Calculus

/-! Moving to one fixed mesh costs at most the mesh radius
times the total bit count, both in price and in directional scores. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma mesh {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ s : Finset E, ∀ x, ‖x‖ ≤ B → ∃ v ∈ s, dist v x ≤ ε := by
  obtain ⟨t,_,finite,cover⟩ := (isCompact_closedBall (0:E) B).finite_cover_balls he
  refine ⟨finite.toFinset,fun x hx => ?_⟩
  have near := cover (show x ∈ Metric.closedBall (0:E) B by simpa using hx)
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp near
  obtain ⟨mem,h⟩ := Set.mem_iUnion.mp hv
  exact ⟨v,finite.mem_toFinset.mpr mem,by rw [dist_comm]; exact (Metric.mem_ball.mp h).le⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem mesh_price [RCLike K] (x y : I → E) {s : Finset E} (hy : ∀ i, y i ∈ s)
    {ρ ε c L : ℝ} (hr : 0 < ρ) (he : 0 < ε)
    (close : ∀ i, dist (y i) (ρ • x i) ≤ ε) (hl : ∑ i, bits (A i) ≤ L)
    {v : (∀ i, A i) → K}
    (h : ∀ p : Price K E, Short p → Fits p (tensorObj (legs A x) v) c) :
    Uniform s (tensorObj (legs A y) v) (ρ*c + ε*L) := by
  let := PriceHull.of_prerequisites
  refine Uniform.of_short (tensorObj_supp.trans (legs_supp hy)) ?_
  intro p hp
  let f := fun x : E => ρ • x
  have res : Fits (p.pull f) (tensorObj (legs A x) v) (ρ*c) := by
    apply Fits.unscale (inv_pos.mpr hr)
    rw [inv_mul_cancel_left₀ hr.ne']
    refine h _ (fun u v => (inv_mul_le_iff₀ hr).mpr ?_)
    change (p.pull f).d u v ≤ ρ * dist u v
    rw [Price.d_pull]
    apply (hp ..).trans
    rw [dist_smul₀,Real.norm_of_nonneg hr.le]
  rw [fits_pull,← tensorObj_map,legs_map] at res
  apply (res.move y).mono
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hl he.le))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right ((hp ..).trans (close i)) (bits_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  in
lemma mesh_score (A : I → Type) {x y : I → E}
    {ε L : ℝ} (he : 0 < ε) (close : ∀ i, dist (y i) (x i) ≤ ε)
    (hl : ∑ i, bits (A i) ≤ L) (J : Finset I) {g : E} (hg : ‖g‖ = 1) :
    Flux.score A x J g ≤ Flux.score A y J g + ε * L := by
  have est := Flux.score_bound A (fun i => x i - y i) hl
    (fun i => by rw [← dist_eq_norm,dist_comm]; exact close i) he.le J g
  simp only [Flux.score,inner_sub_left,mul_sub,Finset.sum_sub_distrib,hg,mul_one] at est
  rw [mul_comm ε]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans est)


lemma denominator (m : Mode) (B : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, precisionCost m (B*n) ≤ δ*n := by
  cases m with
  | none => exact .of_forall (fun _ => mul_nonneg hd.le (Nat.cast_nonneg _))
  | some d =>
    filter_upwards [eventually_poly_le 2 hd,eventually_ge_atTop B,
      eventually_ge_atTop 1] with n bound big pos
    rw [precisionCost,Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    apply le_trans _ bound
    push_cast
    have le : (B:ℝ) ≤ n := by exact_mod_cast big
    have h : (1:ℝ) ≤ n := by exact_mod_cast pos
    nlinarith

end AtgCheck.Volume
