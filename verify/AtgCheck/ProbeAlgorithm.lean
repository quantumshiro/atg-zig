import AtgCheck.ProbeMatchControl

/-! A fixed advised control, the work it incurs, and the resulting probe selection on every tag sequence. The lower margin is independent of the tags and the algorithm constructing the candidate arrays. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Subdivision
open Ribbon AtgCheck.Probe.Dyadic
variable {W g l : ℕ} {P : Params}

def run (W : ℕ) (τ : Order g) :=
  execute (Masks.good (piece W g)) Unit (Fin (2^g)) (levels W) (extra W g)
    (by rw [Fintype.card_fin];exact digit W g) (by unfold extra;positivity)
    (position g).symm ((position g).symm ∘ τ)
    (position g).symm.injective ((position g).symm.injective.comp τ.injective)
    (fun _ => Subsingleton.elim ..)

lemma work (W : ℕ) (τ : Order g) :
    (run W τ).work ≤ Masks.effort (levels W)*2^g := by
  apply advised W g
  simpa using (run W τ).bill

lemma run_eq (W : ℕ) (τ : Order g) :
    (run W τ).result =
      (factory W g).route (fast W g) (position g).symm.injective
        ((position g).symm.injective.comp τ.injective) (fun _ => Subsingleton.elim ..) :=
  result_eq _ _ _ _ _ _ _ _ _ _ _ _

variable [NeZero k] [NeZero l]

def algorithm (P : Params) (k W l : ℕ) [NeZero k] [NeZero l] (τ : Order g) :
    Layout P.M (2^g) (stages W) k l := (build P k W l).layout (fast W g) τ

theorem activated (r : P.Ready k (stages W) l δ) (σ : ∀ h, Order h)
    (x y : (h : ℕ) → Distances (2^h) (stages W) k)
    (hs : 0 < s) (unit : s ≤ 1)
    (box : ∀ᶠ h in atTop, P.Box (x h)) (box' : ∀ᶠ h in atTop, P.Box (y h))
    (core : Tendsto (fun h => (algorithm P k W l (σ h)).discrepancy (x h)) atTop (𝓝 0))
    (excess : 0 < liminf (fun h => P.excess s (x h)) atTop)
    (post : Tendsto (fun h => (algorithm P k W l (σ h)).after s (x h) (y h)) atTop (𝓝 0)) :
    P.fee*P.density k (stages W) l/2 ≤
      liminf (fun h => (algorithm P k W l (σ h)).net s (x h) (y h)) atTop :=
  (build P k W l).activation r (fast W) σ x y hs unit box box' core excess post

end Subdivision

end AtgCheck.Probe
