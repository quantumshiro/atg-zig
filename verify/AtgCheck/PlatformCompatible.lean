import AtgCheck.PlatformSampleCalls

/-! Select the kit using the squared cube gap. The worker assignment
and all local machines here concern the same archive of source predicates. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Filter
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
open scoped Classical

variable (b : Budget) [NeZero b.k] {W l : ℕ} [NeZero l] {P : Params} {K : Kit P b.k W l}

def Compatible (hw : 13 ≤ (rate b).κ*W) (g : Geometry) (C : ClockFor K)
    (L H m j z n : ℕ) : Prop :=
  let a := truth (axes b n) (norm b n) (fun _ => 0)
  let c := config b hw
  Ready b n ∧ c.Valid n ∧ Covers C (rate b).κ L H m n ∧
    a.Install c j z ∧ ∀ s, a.Fits c j z (some s) ∧
      ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)),
        Nonempty (Machine a c g ready rails (some s) C L H m)

theorem compatible (hw : 13 ≤ (rate b).κ*W) (g : Geometry) (C : ClockFor K)
    (L H m j z : ℕ) (route : ∀ᶠ n in atTop, Covers C (rate b).κ L H m n) :
    ∀ᶠ n in atTop, Compatible b hw g C L H m j z n := by
  let c := config b hw
  let D : ℕ → ℕ := fun _ => 0
  have margin : (rate b).ε < c.A := by
    change b.ε < (b.A:ℝ)
    have one : (1:ℝ) ≤ b.A := by exact_mod_cast (show 1 ≤ b.A from by have := b.factor; omega)
    linarith [b.tail]
  have small : (rate b).κ ≤ 1 :=
    (min_le_right (b.a/20) (b.ε/16)).trans (by linarith [b.tail])
  have slow : Slow J (fun n => D n) := by simpa [D] using Slow.const J 0
  have both := together (b:=b) (c:=c) g C L H m rfl margin small (by change 0 < 1; decide)
    (Eventually.of_forall fun _ => le_rfl) slow z
  filter_upwards [eventual b,c.ready,route,both] with n ready valid routed h
  exact ⟨ready,valid,routed,h (axes b n) (norm b n) j⟩

omit [NeZero l] in
theorem predicates_from_gap {bits : ℕ} (gap : AtgCheck.Mesh.Gap (b.k+1) bits)
    (p₀ : ℚ) (hp : 1 < p₀) (minW : ℕ) (g : Geometry) (z : ℕ) :
    ∃ (W : ℕ) (hw : 13 ≤ (rate b).κ*W), minW ≤ W ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P b.k W (length b.k W)) (C : ClockFor K), ∀ L H,
          ∃ m j : ℕ, (b.A:ℝ) < j*(rate b).drop ∧
            ∀ᶠ n in atTop, Compatible b hw g C L H m j z n := by
  obtain ⟨W,mn,hw,_,all⟩ := scales gap p₀ hp (rate b).pos minW
  obtain ⟨j,count⟩ := (rate b).rounds b.A
  refine ⟨W,hw,mn,?_⟩
  filter_upwards [all] with M hM
  obtain ⟨P,e,t,f,h,K,C,works⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,route⟩ := works L H
  exact ⟨m,j,count,compatible b hw g C L H m j z route⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
