import AtgCheck.FeedbackBridgeSupport

/-! Section 15. The local construction is only required on a cofinal
sequence. No flat in the next dimension is used in the argument. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {r : Series.Rate} {c : Config r} {b : Budget}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ℕ → ℕ} {n L H m j : ℕ} {g : Geometry}

open OAI.NumberTheory.HeckeWeil.Flats
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem obstruction (eq : c.A = b.A) (scale : c.w = W) (g : Geometry) (z : ℕ)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n)
    (flat : AdmitsRationalPrice F)
    (width : 512*Poles.ceiling F < g.delta/2*2^b.r)
    (small : Slow StageDescent.Series.J (fun n => D n)) :
    ∃ j : ℕ, (b.A:ℝ) < j*r.drop ∧ ∀ᶠ n in atTop, ∀ a : Platform F b D n,
      ¬(a.Supply c g j C L H m ∧ a.Install c j z) := by
  obtain ⟨j,u,le,h⟩ := pipeline F eq scale g z routing
  refine ⟨j,le,?_⟩
  filter_upwards [h,b.impossible flat u (half_pos g.positive) width (allowance_small b small)]
    with n th no a pair
  obtain ⟨p⟩ := (th a pair.1 pair.2).2
  exact no.false p

omit [NeZero l] in
theorem extend (flat : AdmitsRationalPrice F)
    (width : 512*Poles.ceiling F < g.delta/2*2^b.r)
    (small : Slow StageDescent.Series.J (fun n => D n))
    (p₀ : ℚ) (hp : 1 < p₀) (r : Series.Rate) (minW : ℕ)
    (make : ∀ W : ℕ, minW ≤ W → 13 ≤ r.κ*W → (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) →
      ∀ᶠ M : ℕ in atTop, ∀ P : Params,
        P.W = W → P.t = 1/(2:ℝ)^W → P.p₀ = p₀ → P.M = M →
        ∀ (K : Kit P k W (length k W)) (C : ClockFor K),
          ∃ (c : Config r) (L H z : ℕ), c.A = b.A ∧ c.w = W ∧
          ∀ m, (∀ᶠ n in atTop, Covers C r.κ L H m n) →
          ∀ j : ℕ, (b.A:ℝ) < j*r.drop →
            ∃ᶠ n in atTop, ∃ a : Platform F b D n,
              a.Supply c g j C L H m ∧ a.Install c j z) :
    Euc.Flat (k+1) := by
  by_contra missing
  obtain ⟨_,gap⟩ := AtgCheck.Mesh.missing_iff.mp missing
  obtain ⟨w,mn,growth,div,all⟩ := scales gap p₀ hp r.pos minW
  obtain ⟨_,⟨p,e,t,f,h,K',C',works⟩,build⟩ := (all.and (make w mn growth div)).exists
  obtain ⟨c',L',H',z,eq,scale,run⟩ := build p e t f h K' C'
  obtain ⟨m',route⟩ := works L' H'
  obtain ⟨j',le,no⟩ := obstruction eq scale g z route flat width small
  obtain ⟨_,⟨a,pair⟩,bad⟩ := ((run m' route j' le).and_eventually no).exists
  exact bad a pair

end AtgCheck.Feedback.Bridge
