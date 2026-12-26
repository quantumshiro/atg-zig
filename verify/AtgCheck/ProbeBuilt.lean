import AtgCheck.ProbePlan

/-! The finite and asymptotic estimates for the concrete core. Neither the degree, nor the Lipschitz constant, nor the radius, nor the tolerances depend on the input permutation or the word count. -/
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

local instance : Laws := Laws.hwAssembled

theorem capacity (W g : ℕ) :
    (∑ j, ((fixed W g).size j : ℝ)) ≤ allowance W * (2^g:ℕ) * stages W := by
  have n := NeZero.pos (stages W)
  have e := bus W g
  unfold Ribbon.bus at e
  unfold allowance
  exact_mod_cast (e.le.trans (Nat.le_mul_of_pos_right _ n))

namespace Kit
variable [NeZero k] [NeZero l] (K : Kit P k W l) (p : Rule W g) (τ : Order g)

theorem groups (f : ∀ h, Rule W h) (σ : ∀ h, Order h) :
    Groups P (n:=fun h => 2^h) (fun h => K.layout (f h) (σ h)) (allowance W) := by
  refine ⟨allowance_pos _,Eventually.of_forall (fun h => capacity W h),
    Eventually.of_forall (fun _ _ => rfl),?_⟩
  intro b
  filter_upwards [wide W b] with h a j
  exact a.trans (Nat.cast_le.mpr ((bounds W h) j).1)

theorem bounded : ((K.grid p τ).network k).bounded (Express.degree k K.D K.E) :=
  (supports p τ).bounded (K.tables g) (threshold_pos P k W l g) k

theorem roots :
    Fintype.card (K.layout p τ).Root = 2*(2^g+cost (levels W)*2^g)*(2*k+1) := by
  have e := bus W g
  unfold Ribbon.bus at e
  change Fintype.card (Grid.Site (Column (2^g) (fixed W g).size) k) = _
  rw [Express.roots,e]

def sensitivity (K : Kit P k W l) :=
  √((2*(1+allowance W*stages W)*(2*k+1))*
    ((Express.degree k K.D K.E+1 : ℕ):ℝ)^(Grid.radius (stages W) l))

theorem changes (x y : Distances (2^g) (stages W) k) :
    |(K.layout p τ).discrepancy x-(K.layout p τ).discrepancy y| ≤
      K.sensitivity * √((∑ i, (x i-y i)^2)/(2^g:ℕ)) :=
  (supports p τ).changes (K.tables g) (threshold_pos P k W l g)
    (capacity W g) P.radius.le x y (fun _ _ => False) (Grid.radius (stages W) l)

theorem after_changes (x y z : Distances (2^g) (stages W) k) :
    |(K.layout p τ).after s z x-(K.layout p τ).after s z y| ≤
      K.sensitivity * √((∑ i, (x i-y i)^2)/(2^g:ℕ)) :=
  (supports p τ).changes (K.tables g) (threshold_pos P k W l g)
    (capacity W g) P.radius.le x y
    ((K.grid p τ).extra ((K.layout p τ).probesFor s z)) (Grid.radius (stages W) l)

theorem activation (r : P.Ready k (stages W) l δ)
    (f : ∀ h, Rule W h) (σ : ∀ h, Order h)
    (x y : (h : ℕ) → Distances (2^h) (stages W) k)
    (hs : 0 < s) (unit : s ≤ 1)
    (box : ∀ᶠ h in atTop, P.Box (x h)) (box' : ∀ᶠ h in atTop, P.Box (y h))
    (core : Tendsto (fun h => (K.layout (f h) (σ h)).discrepancy (x h)) atTop (𝓝 0))
    (excess : 0 < liminf (fun h => P.excess s (x h)) atTop)
    (post : Tendsto (fun h => (K.layout (f h) (σ h)).after s (x h) (y h)) atTop (𝓝 0)) :
    P.fee*P.density k (stages W) l/2 ≤
      liminf (fun h => (K.layout (f h) (σ h)).net s (x h) (y h)) atTop :=
  activation_bound r (K.groups f σ) hs unit box box' core excess post

end Kit
end Subdivision

end AtgCheck.Probe
