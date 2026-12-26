import AtgCheck.Frames

/-! Selecting a single isometric frame for a finite family of comparison tests. -/
noncomputable section
namespace AtgCheck.Frame
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube
open MeasureTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

def discrepancy (p : Price ℚ (Blocks E n)) (t : E × Obj ℚ E) : (Fin n → Rot E) → ℝ :=
  jump (fun u => p.pull (bundle u) t.2) (fun _ => mirror t.1)

lemma discrepancy_eq (p : Price ℚ (Blocks E n)) (t : E × Obj ℚ E) (u : Fin n → Rot E) :
    discrepancy p t u =
      (p.pull (bundle u) t.2 - (p.pull (bundle u)).pull (ℝ ∙ t.1)ᗮ.reflection t.2)^2 := by
  simp only [discrepancy, jump]
  rw [reflected t.1 u, Price.pull_comp]

variable [Laws]

theorem small_energy (p : Price ℚ (Blocks E n)) (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (t : E × Obj ℚ E) {C : ℝ} (hc : Control t.2 (fun v => 2 * ‖v‖) C) :
    (∫ u, discrepancy p t u ∂Measure.haar) ≤
      2 * ((Measure.haar : Measure (Fin n → Rot E)).real Set.univ * C^2) := by
  have h := placement_cont hp t.2 (@bundle E _ _ _ n) bundle_cont
  refine frame_energy _ h (mirror t.1) (mirror_inv t.1) _ ?_
  intro u
  exact drops hp hh t.2 (bundle u)
    (fun i => bundle (toggle (mirror t.1) {i} * u)) _ _ hc (bundle_moves u (mirror t.1))

lemma single_frame (p : Price ℚ (Blocks E n)) (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (s : Finset (E × Obj ℚ E)) (C : Obj ℚ E → ℝ)
    (hc : ∀ x, Control x (fun v => 2 * ‖v‖) (C x)) :
    ∃ u : Fin n → Rot E, ∀ t ∈ s, discrepancy p t u ≤ ∑ i ∈ s, 2 * C i.2 ^ 2 := by
  let μ : Measure (Fin n → Rot E) := Measure.haar
  have cont (t : E × Obj ℚ E) : Continuous (discrepancy p t) :=
    jump_cont (placement_cont hp t.2 _ bundle_cont) _
  let F := fun u => ∑ t ∈ s, discrepancy p t u
  have hF : Continuous F := continuous_finsetSum _ fun t _ => cont t
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  refine ⟨u, fun t ht => ?_⟩
  have b : F u ≤ ∑ i ∈ s, 2 * C i.2 ^ 2 := by
    apply le_of_mul_le_mul_left _ (measureReal_univ_pos (μ := μ))
    calc
      μ.real Set.univ * F u = ∫ _ : Fin n → Rot E, F u ∂μ := by rw [integral_const, smul_eq_mul]
      _ ≤ ∫ v, F v ∂μ := integral_mono (integrable_const _)
        (hF.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun v => hu (Set.mem_univ v))
      _ = ∑ i ∈ s, ∫ v, discrepancy p i v ∂μ := integral_finsetSum _
        fun i _ => (cont i).integrable_of_hasCompactSupport (.of_compactSpace _)
      _ ≤ μ.real Set.univ * ∑ i ∈ s, 2 * C i.2 ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        apply (small_energy p hp hh i (hc i.2)).trans
        exact (mul_left_comm _ _ _).le
  exact (Finset.single_le_sum (f := fun i => discrepancy p i u)
    (fun i _ => sq_nonneg _) ht).trans b

def Seeds := ∀ d : ℕ, ∃ p : Price ℚ (EuclideanSpace ℝ (Fin d)), p.d = dist

theorem approximate (seed : Seeds) (s : Finset (E × Obj ℚ E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Price ℚ E, p.d = dist ∧ FlatGrid.Homog p ∧
      ∀ t ∈ s, |p t.2 - p.pull (ℝ ∙ t.1)ᗮ.reflection t.2| ≤ ε := by
  choose C hc using fun x : Obj ℚ E => control_exists x (fun v => 2 * ‖v‖) (by intro; positivity)
  let B := ∑ t ∈ s, 2 * C t.2 ^ 2
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by unfold B; positivity) hn
  obtain ⟨p, hp, _, hh⟩ := homogeneous_flat (E:=Blocks E n) seed
  obtain ⟨u, hu⟩ := single_frame p hp hh s C hc
  let k := (√(n:ℝ))⁻¹
  have hk : 0 < k := by unfold k; positivity
  let q := p.pull (bundle u)
  refine ⟨q.scale k hk.le, ?_, ?_, ?_⟩
  · funext x y
    unfold q
    rw [Price.d_scale, Price.d_pull, hp, bundle_dist]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.2 hn').ne' _
  · intro t ht x
    change k * (p.pull (bundle u)).pull (t • ·) x = t * (k * p.pull (bundle u) x)
    rw [← Price.pull_comp, show bundle u ∘ (t • ·) = fun j => t • bundle u j from
      funext fun j => bundle_scale u j t, hh.place ht]
    ring
  · intro t ht
    have b := hu t ht
    rw [discrepancy_eq] at b
    change |k * q t.2 - k * q.pull (ℝ ∙ t.1)ᗮ.reflection t.2| ≤ ε
    rw [← mul_sub, abs_mul, abs_of_pos hk, show k = (√(n:ℝ))⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hn'.le]
    exact b.trans ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn).le

end AtgCheck.Frame
