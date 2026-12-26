import AtgCheck.ProbeChoice
import AtgCheck.CubeGap

/-! Theorem 12.1, specialized to n = 2^g. The proof uses the maximal-dimension hypothesis only through common_coordinates. All laws of the modular spectrum are supplied by OpenAI's verified implementation. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

local instance : Laws := Laws.hwAssembled
open AtgCheck.Probe.Dyadic

/-- All inputs of each height are allowed. In particular the same
matching algorithm works on the g⁻² grid and at rational s. -/
def Forces (P : Params) (k N l : ℕ) [NeZero l] :=
  ∀ (A : (g : ℕ) → Layout P.M (2^g) N k l)
    (x y : (g : ℕ) → Distances (2^g) N k) (C s : ℝ),
    Groups P A C → 0 < s → s ≤ 1 →
    (∀ᶠ g in atTop, P.Box (x g)) → (∀ᶠ g in atTop, P.Box (y g)) →
    Tendsto (fun g => (A g).discrepancy (x g)) atTop (𝓝 0) →
    0 < liminf (fun g => P.excess s (x g)) atTop →
    Tendsto (fun g => (A g).after s (x g) (y g)) atTop (𝓝 0) →
    0 < liminf (fun g => (A g).net s (x g) (y g)) atTop

theorem ready_forces {P : Params} {N l : ℕ} [NeZero k] [NeZero N] [NeZero l]
    (r : P.Ready k N l δ) : Forces P k N l := by
  intro A x y C s h hs hu hx hy h₁ h₂ h₃
  exact activation (n:=fun g => 2^g) r h hs hu hx hy h₁ h₂ h₃

/-- Exact quantifier order. Every sufficiently large multiple W of
the denominator has Wp₀ integral. Every sufficiently large radius
then admits a rational coefficient, a uniform tolerance, and the
selection rule Layout.probesFor with a strictly positive margin. -/
theorem distance_changes [NeZero k] (short : ¬ Flat (k+1)) (q : ℚ) (h : 1 < q) :
    ∀ᶠ m : ℕ in atTop,
      let W := q.den*m
      (∃ a : ℕ, (W:ℝ)*(q:ℝ) = a) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop, ∃ P : Params,
          P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = q ∧ P.M = M ∧
          P.c = coefficient k W M ∧ P.Ready k (stages W) (length k W) δ ∧
          Forces P k (stages W) (length k W) := by
  filter_upwards [infinitely_many k q h] with m g
  obtain ⟨δ,d,e⟩ := ready short g.1
  refine ⟨g.2,δ,d,?_⟩
  filter_upwards [e] with M u
  obtain ⟨b,r⟩ := u
  exact ⟨parameters g.1 M b,rfl,step_eq _,rfl,rfl,rfl,r,ready_forces r⟩

end AtgCheck.Probe
