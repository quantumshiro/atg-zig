import AtgCheck.TagRouteClock

/-! Instantiating all scopes on the actual sparse layout. The root count, overlap and menu threshold are uniform over the input permutation and the linear-time coloring strategy. -/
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

def roots (W k : ℕ) := 2*(1+allowance W)*(2*k+1:ℝ)

lemma roots_pos (W k : ℕ) : 0 < roots W k := by
  have a := allowance_pos W
  unfold roots
  positivity

def groupSize (K : Kit P k W l) :=
  Neighborhood.width (Express.degree k K.D K.E) (Grid.radius (stages W) l)

abbrev ClockFor (K : Kit P k W l) :=
  Clock P k (stages W) l (groupSize K) (roots W k)

lemma count (K : Kit P k W l) (p : Rule W g) (τ : Order g) :
    (Fintype.card (K.layout p τ).Root:ℝ) = ((2^g:ℕ):ℝ)*roots W k := by
  rw [K.roots,roots,allowance]
  push_cast
  ring


lemma uniform {Y : ℕ → Type} (start : ∀ g, Y g) (p : ∀ g, Y g → Prop)
    (work : ∀ f : ∀ g, Y g, ∀ᶠ g : ℕ in atTop, p g (f g)) :
    ∀ᶠ g : ℕ in atTop, ∀ y, p g y := by
  have e (g) : ∃ y : Y g, p g y → ∀ z, p g z := by
    by_cases a : ∀ z, p g z
    · exact ⟨start g,fun _ => a⟩
    push Not at a
    obtain ⟨x,h⟩ := a
    exact ⟨x,fun d => (h d).elim⟩
  choose f hf using e
  exact (work f).mono hf

lemma spares (K : Kit P k W l) :
    ∀ᶠ g : ℕ in atTop, ∀ (p : Rule W g) (τ : Order g), P.Spare l (K.layout p τ).board k := by
  have h := uniform (Y:=fun g => Rule W g × Order g) (fun g => (fast W g,Equiv.refl _))
    (fun _ u => P.Spare l (K.layout u.1 u.2).board k)
    (fun f => (K.groups (fun g => (f g).1) (fun g => (f g).2)).spare)
  filter_upwards [h] with g a p τ
  exact a (p,τ)

def family (C : ClockFor K) (p : Rule W g) (τ : Order g) (w : ℕ) :
    Rules.ScopeFamily (K.layout p τ) C.localRules (C.spec.atHeight g w) :=
  Neighborhood.deploy (K.grid p τ) P C.localRules (C.spec.atHeight g w)
    (K.bounded p τ) ((count K p τ).le.trans (by rw [Settings.atHeight];simp [C.root]))
    C.fixed.extent C.fixed.label
    (C.fixed.threshold.le.trans (min_le_left ..)) (C.fixed.threshold.le.trans (min_le_right ..))

theorem works (C : ClockFor K) :
    ∃ w₀ : ℕ, ∀ᶠ g : ℕ in atTop, ∀ w ≥ w₀,
      C.localRules.Valid (C.spec.atHeight g w) ∧
      ∀ (p : Rule W g) (τ : Order g), (C.spec.atHeight g w).Good (K.layout p τ) := by
  obtain ⟨w₀,d⟩ := C.works
  refine ⟨w₀,?_⟩
  filter_upwards [C.wide,d,spares K] with g u v s w a
  exact ⟨u w,fun p τ => v w a _ _ (s p τ) (count K p τ).le⟩

end Hardware

end AtgCheck.TagRoute
