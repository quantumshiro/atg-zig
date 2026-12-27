import AtgCheck.TagRouteCalibration

/-! Selecting thresholds, tick resolution, supply and correction capacity, clipping reserve, and local decrease. The transmitted tree length is bounded by the number of local links times their maximum cost. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

variable {P : Params} {U : Rules} {H r h m W : ℕ} {σ R : ℝ}

def Settings.atHeight (D : Settings) (g w : ℕ) := {D with g,w}

namespace Calibration

def stop (H : ℕ) := 1/((H:ℝ)^4+1)

structure Fixed (U : Rules) (H r : ℕ) (R b η : ℝ) : Prop where
  extent : U.r = r
  label : U.b = b
  threshold : U.η = η
  tree : (r:ℝ)*b ≤ U.C
  quantum : 0 < U.q
  positive : 0 < U.α
  rate : ∃ a : ℚ, U.α = a
  gain : 0 < Pile.profit U.density U.h * U.α/2
  advice : ∀ L H : ℕ, ∃ m : ℕ, ∀ᶠ w : ℕ in atTop, ∃ T : U.Plan w L H, T.m = m
  valid : ∀ᶠ g : ℕ in atTop, ∀ w m L : ℕ, ∀ δ γ : ℝ,
    γ ≤ Pile.profit U.density U.h * U.α/2 →
      U.Valid ⟨H,m,L,g,w,R,δ,γ⟩

lemma constants (H r : ℕ) (hp : 0 < H) (b R η : ℝ)
    (hb : 0 < b) (hR : 0 < R) (hη : 0 < η) :
    ∃ U, Fixed U H r R b η := by
  let C := max 1 ((r:ℝ)*b)
  let ε := η/4/R
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨h,hh,tick⟩ := large (3*r+3) p
  obtain ⟨q,q₀⟩ := exists_nat_gt (h*b+3)
  have hq : 0 < q := by exact Nat.cast_pos.mp (lt_trans (by positivity) q₀)
  let s := r*q+r
  have g := Harvest.density_pos r hb hη
  have hσ : 0 < stop H/2 := by unfold stop; positivity
  obtain ⟨a,a₀,u,c⟩ := dose hp s hh hσ g
  have ar : 0 < (a:ℝ) := by exact_mod_cast a₀
  let U : Rules := ⟨r,b,C,η,ε,h,q,s,a⟩
  have z : 0 < U.density := g
  have w : 0 < Pile.profit U.density U.h * U.α/2 :=
    div_pos (mul_pos (div_pos z (mul_pos (by norm_num) (Nat.cast_pos.mpr hh))) ar) (by norm_num)
  refine ⟨U,rfl,rfl,rfl,le_max_right ..,hq,ar,⟨a,rfl⟩,w,fun _ _ =>
    Rules.eventual _ _ _ (le_max_left ..) hh ar,?_⟩
  filter_upwards [fine R hη,tiny 1 (one_div_pos.mpr (Nat.cast_pos.mpr hh))]
    with g i j w m L δ γ d
  exact ⟨hb,le_max_left ..,hη,p,hh,hq,(div_mul_cancel₀ _ hR.ne').le,i,
    by simpa using j,Nat.le_add_left ..,Nat.le_add_right ..,q₀.le,tick,ar,u,c,d⟩

end Calibration

end AtgCheck.TagRoute
