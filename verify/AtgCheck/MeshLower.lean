import AtgCheck.TileMesh

/-! A uniform version of the boundary estimate for bounded positions.
The proposed incident sets only need to attain an integrable score.
Optimize over their finite range after moving to the mesh. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem bounded_boundary [Nontrivial E] (K : Type) [RCLike K] (flat : AdmitsRationalPrice E)
    {μ : Measure E} (ang : Angular E μ) {m : Mode} (hm : Valid m)
    (B L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀,
      ∀ (I : Type) [Fintype I] (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)],
        (∑ i, bits (A i)) ≤ L*n →
      ∀ (x : I → E) (ρ : ℝ), 0 < ρ → (∀ i, ‖ρ • x i‖ ≤ B) →
      ∀ (b z : (∀ i, A i) → K), b ≠ 0 → (∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1) →
      ∀ (inc : E → Finset I),
        (∀ g, Function.Bijective (fun j : Function.support b => fun i : inc g => j.1 i)) →
      ∀ (h : ℕ), precisionCost m h ≤ δ*n → Near m (Q*n) h b z →
      ∀ (c : ℝ), 0 ≤ c →
        (∀ p : Price K E, Short p → Fits p (tensorObj (legs A x) z) c) →
        let f := fun g => Flux.score A (fun i => ρ • x i) (inc g) g
        Integrable f μ → (∫ g, f g ∂μ) ≤ ρ*c + ε*n := by
  obtain ⟨e,ep,_,lim⟩ := Flux.tune ((1+μ.real Set.univ)*L) (half_pos he)
  obtain ⟨s,net⟩ := mesh (E := E) ep B
  obtain ⟨δ,hδ,Q,n₀,step⟩ := (Flux.boundary K ang).bound flat s m hm L (ε/2) (half_pos he)
  refine ⟨δ,hδ,Q,n₀,?_⟩
  intro n hn I _ A _ _ load x ρ hr hx b z live sign inc unique h limit near c hc prices f int
  choose y hy close using fun i => net _ (hx i)
  let V := ((Set.range inc).toFinite).toFinset
  have has (g) : inc g ∈ V := (Set.range inc).toFinite.mem_toFinset.mpr ⟨g,rfl⟩
  obtain ⟨walls,k,nw,hk,loc,best,_⟩ := Flux.optimum ang A y V ⟨_,has 0⟩
  have dec (g : E) (_ : g ∈ directions E walls) :
      Function.Bijective (fun j : Function.support b => fun i : k g => j.1 i) := by
    obtain ⟨w,hw⟩ := (Set.range inc).toFinite.mem_toFinset.mp (hk g)
    rw [← hw]
    exact unique w
  have pos : 0 ≤ L*n := (Finset.sum_nonneg fun i _ => bits_nonneg (A i)).trans load
  obtain ⟨int',est⟩ := step n hn I A load y hy b z live sign walls k nw loc dec h limit near
    (ρ*c+e*(L*n)) (by positivity) (mesh_price x y hy hr ep close load prices)
  let F := fun g => Flux.score A y (k g) g
  change Integrable F μ at int'
  change (∫ g, F g ∂μ) ≤ _ at est
  have := ang.finite
  have cmp : (∫ g, f g ∂μ) ≤ ∫ g, F g + e*(L*n) ∂μ := by
    apply integral_mono_ae int (int'.add (integrable_const _))
    filter_upwards [ang.unit] with g unit
    exact (mesh_score A ep close load (inc g) unit).trans
      (add_le_add (best g _ (has g)) le_rfl)
  rw [integral_add int' (integrable_const _),integral_const,smul_eq_mul] at cmp
  linarith only [cmp,est,mul_le_mul_of_nonneg_right lim (Nat.cast_nonneg n)]

end AtgCheck.Volume
