import AtgCheck.ProbeLimit

/-! Approximation of signed displacements in the same coordinates as all endpoint distances. The lower inequality uses the opposite end of the receiving column. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

structure Measures (p : Price ℚ (C × Layer k)) (M ε : ℝ) (z : C → Space k) : Prop where
  endpoints (j l : C) : |p.d (j,none) (l,none) - dist (z j) (z l)| ≤ ε
  signed (j l : C) (u : Axis k) :
    |p.d (j,none) (l,some u) - M - component u (z l - z j)| ≤ ε

variable [Laws]
lemma Measures.of_upper {p : Price ℚ (C × Layer k)} {z : C → Space k}
    (h : Columns p M H δ) (small : δ ≤ ε/2)
    (ends : ∀ j l, |p.d (j,none) (l,none) - dist (z j) (z l)| ≤ ε)
    (upper : ∀ j l (u : Axis k), p.d (j,none) (l,some u) - M - component u (z l - z j) ≤ ε/2) :
    Measures p M ε z := by
  refine ⟨ends,fun j l u => abs_le.mpr ⟨?_,?_⟩⟩
  · have hi := upper j l (flip u)
    rw [component_flip] at hi
    have tri := d_tri p (l,some u) (j,none) (l,some (flip u))
    rw [d_comm p _ (j,none)] at tri
    linarith [h.catalyst l u]
  · linarith [h.slack,upper j l u]

namespace Experiment
variable {U : Ultrafilter I} (e : Experiment C k H U) {z : C → Space k} [NeZero k]

def Realizes (z : C → Space k) : Prop :=
  ∀ j l (x y : Ray k), Tendsto (fun i => (rays (e.q i)).d (j,x) (l,y)) U
    (𝓝 (dist (z j+x.loc) (z l+y.loc)))

lemma Realizes.centers {e : Experiment C k H U} (h : e.Realizes z) (pos : 0 < ε) (j l : C) :
    ∀ᶠ i in (U : Filter I), |(e.p i).d (j,none) (l,none) - dist (z j) (z l)| ≤ ε := by
  have t := h j l (origin k) (origin k)
  simp only [origin_loc,add_zero] at t
  filter_upwards [(Metric.tendsto_nhds.mp t) ε pos] with i g
  rw [← (e.extension i).centers (e.test i)]
  exact (Real.dist_eq _ _ ▸ g).le

lemma Realizes.reading {e : Experiment C k H U} (h : e.Realizes z) (pos : 0 < ε)
    (j l : C) (u : Axis k) :
    ∀ᶠ i in (U : Filter I), (e.p i).d (j,none) (l,some u) - e.length i -
      component u (z l - z j) ≤ ε := by
  let v := z l - z j
  obtain ⟨R,hR,a,b⟩ : ∃ R : ℝ, 0 < R ∧ 2*‖v‖ ≤ R ∧ ‖v‖^2/R < ε := by
    let r := 1 + 2*‖v‖ + ‖v‖^2/ε
    have ep : 0 < r := by unfold r; positivity
    refine ⟨r,ep,?_,?_⟩
    · unfold r
      linarith [div_nonneg (sq_nonneg ‖v‖) pos.le]
    · rw [div_lt_iff₀ ep,mul_comm,← div_lt_iff₀ pos]
      unfold r
      linarith [norm_nonneg v]
  let x : Ray k := ⟨u,R,hR.le⟩
  have t := (h j l (origin k) x).sub_const R |>.add e.fine
  simp only [origin_loc,add_zero] at t
  have u₁ : dist (z j) (z l+x.loc) - R < component u v + ε := by
    rw [dist_comm,dist_eq_norm,show z l+x.loc-z j = v + R • dir u from by
      change z l + R • dir u - z j = z l - z j + R • dir u
      abel]
    linarith [(abs_le.mp (estimate u v hR a)).2]
  filter_upwards [e.long.eventually_ge_atTop R,t.eventually_lt_const u₁] with i r w
  exact (sub_le_iff_le_add'.mpr (((e.extension i).reading (e.test i) j l x r).trans w.le))

lemma measures [Finite C] (h : e.Realizes z) (pos : 0 < ε) :
    ∀ᶠ i in (U : Filter I), Measures (e.p i) (e.length i) ε z := by
  have ends : ∀ᶠ i in (U : Filter I), ∀ j l,
      |(e.p i).d (j,none) (l,none) - dist (z j) (z l)| ≤ ε :=
    eventually_all.mpr fun j => eventually_all.mpr (h.centers pos j)
  have readings : ∀ᶠ i in (U : Filter I), ∀ j l u,
      (e.p i).d (j,none) (l,some u) - e.length i - component u (z l - z j) ≤ ε/2 :=
    eventually_all.mpr fun j => eventually_all.mpr fun l =>
      eventually_all.mpr (h.reading (half_pos pos) j l)
  filter_upwards [ends,readings,e.fine.eventually_le_const (half_pos pos)] with i a b d
  exact Measures.of_upper (e.test i) d a b

theorem common [Fintype C] [Nonempty C] (pos : 0 < H) (short : ¬ Flat (k+1)) :
    ∃ z, e.Realizes z := by
  obtain ⟨p,r,lim⟩ := e.limit
  obtain ⟨z,pz⟩ := r.coordinates pos short
  refine ⟨z,fun j l x y => ?_⟩
  rw [← pz]
  exact lim _ _

end Experiment


/-- Common coordinates for the original antipodal columns, at every
sufficiently large radius. The tolerance and threshold are independent
of the particular metric or of the permutation being tested. -/
theorem common_coordinates (C : Type) [Fintype C] [Nonempty C] [NeZero k]
    (short : ¬ Flat (k+1)) (bound : 0 < H) (accuracy : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ M, M₀ ≤ M → ∀ δ, δ ≤ δ₀ →
      ∀ p : Price ℚ (C × Layer k), Columns p M H δ → ∃ z, Measures p M ε z := by
  by_contra! no
  choose M m δ d p test bad using fun n : ℕ =>
    no (n+1) (by positivity) (1/(n+1)) (by positivity)
  choose q u using fun n => sample_columns (p n) (test n).radius
  have long : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ M i by linarith [m i])) tendsto_natCast_atTop_atTop
  have fine : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (test i).slack) d
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let e : Experiment C k H U := ⟨M,δ,p,q,test,u,long.mono_left (Ultrafilter.of_le _),
    fine.mono_left (Ultrafilter.of_le _)⟩
  obtain ⟨z,h⟩ := e.common bound short
  obtain ⟨i,hi⟩ := (e.measures h accuracy).exists
  exact bad i z hi

end AtgCheck.Probe
