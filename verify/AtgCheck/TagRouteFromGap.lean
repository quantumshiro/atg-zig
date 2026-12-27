import AtgCheck.TagRouteTransport

/-! A uniform geometric policy for actual total permutations on padded
slots. The clock and the power do not depend on the requested tags. -/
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


def Enabled (C : ClockFor K) (L H m g w : ℕ) :=
  (∀ i, (fixed W g).size i < 2^g) ∧
  ∃ (v : C.localRules.Valid (C.spec.atHeight g w))
    (T : C.localRules.Plan w L H), T.m = m ∧
    ∀ τ : Order g, (Subdivision.run W τ).work ≤ Masks.effort (levels W)*2^g ∧
      (∀ (X : Type) (zero : X) (x y : Fin (2^g) → X),
        (∃! f, Express.Network (harness W g) (slots (fast W g) τ) τ zero x y f) ↔
          ∀ i, y (τ i) = x i) ∧
      ∃ (good : (C.spec.atHeight g w).Good (K.layout (fast W g) τ))
        (order : (family C (fast W g) τ w).Choices T),
        Settings.total (Rules.ScopeFamily.policy good v order) < 6

theorem enable (C : ClockFor K) (pos : 0 < W) (big : 2*slack W < g)
    {m : ℕ} (h : Runs C L H m g w) : Enabled C L H m g w := by
  obtain ⟨v,T,pow,a⟩ := h
  refine ⟨fun i => ?_,v,T,pow,fun τ => ?_⟩
  · have h₂ : 2 ≤ 2^W := (show 2 = 2^1 by decide).le.trans
      (Nat.pow_le_pow_right (by decide) pos)
    apply ((bounds W g i).2).trans_lt
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have d := (digits W g).1.trans (Nat.div_le_div_left h₂ (by decide))
    omega
  obtain ⟨good,⟨ord⟩,pay⟩ := a (fast W g) τ
  exact ⟨work W τ,fun _ => (supports (fast W g) τ).unique,good,ord,pay ord⟩

omit [NeZero l] in
theorem from_gap {b : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) b) (p₀ : ℚ) (hp : 1 < p₀) :
    ∀ᶠ j : ℕ in atTop,
      let W := p₀.den*j
      (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) ∧ ∀ᶠ M : ℕ in atTop,
        ∃ P : Params, P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
          ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
            ∃ m w₀ : ℕ, ∀ᶠ g : ℕ in atTop, ∀ w ≥ w₀, Enabled C L H m g w := by
  have no := AtgCheck.Mesh.missing_iff.mpr ⟨b,gap⟩
  filter_upwards [permutations no p₀ hp,eventually_gt_atTop 0] with j a hj
  refine ⟨a.1,?_⟩
  filter_upwards [a.2] with M hM
  obtain ⟨P,e,t,f,h,K,C,b'⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,w₀,z'⟩ := b' L H
  refine ⟨m,w₀,?_⟩
  filter_upwards [z',eventually_gt_atTop (2*slack (p₀.den*j))] with g runs big w hw
  exact enable C (Nat.mul_pos p₀.den_pos hj) big (runs w hw)

end Hardware
end AtgCheck.TagRoute
