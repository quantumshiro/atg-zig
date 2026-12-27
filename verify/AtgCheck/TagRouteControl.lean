import AtgCheck.TagRouteHardware

/-! Uniform one-permutation schedule and quantifier order. One clipping cap, mesh and structural tree budget work for arbitrary numerical rates, with a new finite template power after those rates are chosen. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Hardware
open Calibration Subdivision AtgCheck.Probe.Dyadic
variable [NeZero k] [NeZero l] {P : Params} {W g w L H : ℕ}
  {K : Kit P k W l}

def Runs (C : ClockFor K) (L H m g w : ℕ) :=
  ∃ (v : C.localRules.Valid (C.spec.atHeight g w))
    (T : C.localRules.Plan w L H), T.m = m ∧
    ∀ (p : Rule W g) (τ : Order g),
      ∃ good : (C.spec.atHeight g w).Good (K.layout p τ),
        Nonempty ((family C p τ w).Choices T) ∧
        ∀ order : (family C p τ w).Choices T,
          Settings.total (Rules.ScopeFamily.policy good v order) < 6

theorem controller (C : ClockFor K) (L H : ℕ) :
    ∃ m w₀ : ℕ, ∀ᶠ g : ℕ in atTop, ∀ w ≥ w₀, Runs C L H m g w := by
  obtain ⟨m,b⟩ := C.fixed.advice L H
  obtain ⟨w₁,e⟩ := eventually_atTop.mp b
  obtain ⟨w₂,f⟩ := works C
  refine ⟨m,max w₁ w₂,?_⟩
  filter_upwards [f] with g a w hw
  obtain ⟨T,c⟩ := e w (le_trans (le_max_left ..) hw)
  obtain ⟨v,j⟩ := a w (le_trans (le_max_right ..) hw)
  exact ⟨v,T,c,fun p τ => ⟨j p τ,(family C p τ w).choices T v,
    fun order => Rules.ScopeFamily.paid (j p τ) v order⟩⟩

theorem exists_clock (W : ℕ) (a : 10 ≤ W) (hw : P.W = W) (ht : P.t = 1/(2:ℝ)^W)
    (r : P.Ready k (stages W) l δ) (K : Kit P k W l) :
    Nonempty (ClockFor K) :=
  clock r (Penalty.bound a hw ht) _ (roots_pos ..)

omit [NeZero l] in
theorem permutations (short : ¬ Flat (k+1)) (p₀ : ℚ) (hp : 1 < p₀) :
    ∀ᶠ j : ℕ in atTop,
      let W := p₀.den*j
      (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) ∧ ∀ᶠ M : ℕ in atTop,
        ∃ P : Params, P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
          ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
            ∃ m w₀ : ℕ, ∀ᶠ g : ℕ in atTop, ∀ w ≥ w₀, Runs C L H m g w := by
  filter_upwards [distance_changes short p₀ hp,eventually_ge_atTop 10] with j h b
  have w := b.trans (Nat.le_mul_of_pos_left j p₀.den_pos)
  obtain ⟨e,δ,_,z⟩ := h
  refine ⟨e,?_⟩
  filter_upwards [z] with M a
  obtain ⟨P,q,t,d,f,_,r,_⟩ := a
  let K := build P k (p₀.den*j) (length k (p₀.den*j))
  obtain ⟨C⟩ := exists_clock _ w q t r K
  exact ⟨P,q,t,d,f,K,C,controller C⟩

end Hardware

end AtgCheck.TagRoute
