import AtgCheck.TagRouteAllHeights

/-! The same clock, template power and hardware are used at every
height, over every nonrail assignment, and in the final boot. -/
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

namespace Platform

/-- One service for the initial compressor, the local routing invocations
and the final hardware. The argument provides every permutation policy
at the actual heights and widths. -/
def Supply (a : Platform F b D n) (c : Config r) (g : Geometry) (j : ℕ)
    (C : ClockFor K) (L H m : ℕ) :=
  ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)),
    (∀ i, i < ready.schedule.J →
      Enabled C L H m (ready.schedule.g i) (width r.κ (ready.schedule.g i))) →
    c.Local a.archive.program a.frame.layout g ready rails j

theorem layers {a : Platform F b D n} (s : a.Supply c g j C L H m)
    (policy : Covers C r.κ L H m n) : a.Layers c g j :=
  fun ready rails => (s ready rails (fun _ hi => policy _ (ready.schedule.running hi))).builds

end Platform

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem pipeline (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (eq : c.A = b.A) (_scale : c.w = W) (g : Geometry) (z : ℕ)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n) :
    ∃ j u : ℕ, (b.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
        a.Supply c g j C L H m → a.Install c j z →
        a.Result c g j z u ∧ Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨j,u,le,ok⟩ := simultaneous F eq g z
  refine ⟨j,u,le,?_⟩
  filter_upwards [routing,ok] with n policy th D a make install
  exact th a (Platform.layers make policy) install

/- The gap controls the choice of the fixed kit. Local synthesis is
asked only for the resulting kit, after fixing the dyadic exponent.
No price saving, approximation of the full network or correctness of
a self-interpreter is among the local inputs. -/
omit [NeZero l] in
theorem conditional (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {gapBits : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) gapBits)
    (p₀ : ℚ) (hp : 1 < p₀) (r : Series.Rate) (minW : ℕ) :
    ∃ W : ℕ, minW ≤ W ∧ 13 ≤ r.κ*W ∧ (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
          ∃ m, ∀ (b : Budget) (c : Config r), c.A = b.A → c.w = W →
            ∀ (g : Geometry) (z : ℕ), ∃ j u : ℕ, (b.A:ℝ) < j*r.drop ∧
            ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
              a.Supply c g j C L H m → a.Install c j z →
              a.Result c g j z u ∧ Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨W,mn,growth,div,all⟩ := scales gap p₀ hp r.pos minW
  refine ⟨W,mn,growth,div,?_⟩
  filter_upwards [all] with M hM
  obtain ⟨P,e,t,f,h,K,C,works⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,route⟩ := works L H
  exact ⟨m,fun _ _ eq scale g z => pipeline F eq scale g z route⟩

end AtgCheck.Feedback.Bridge
