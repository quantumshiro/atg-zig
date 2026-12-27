import AtgCheck.TagRouteConstants

/-! All controller choices are fixed before precision. For every sufficiently large g and w they work simultaneously at every size and on every layout satisfying the geometric hypotheses. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Calibration
open Tests
variable [NeZero k] [NeZero N] [NeZero l]
  {P : Params} {U : Rules} {D : Settings} {H r W : ℕ} {R : ℝ}

def tolerance (P : Params) (k N l : ℕ) (δ : ℝ) :=
  min (δ/(2*N)) (post P k N l δ)

lemma positive (P : Params) (h : 0 < δ) : 0 < tolerance P k N l δ := by
  have a : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact lt_min (by positivity)
    (div_pos (mul_pos Params.density_pos h) (by norm_num))

structure Clock (P : Params) (k N l : ℕ) [NeZero l] (r : ℕ) (R : ℝ) where
  spec : Settings
  localRules : Rules
  root : spec.R = R
  fixed : Fixed localRules spec.H r R (Neighborhood.labelBound P N)
    (tolerance P k N l spec.δ)
  wide : ∀ᶠ g : ℕ in atTop, ∀ w : ℕ, localRules.Valid (spec.atHeight g w)
  works : ∃ w₀, ∀ᶠ g : ℕ in atTop, ∀ w : ℕ, w₀ ≤ w →
    ∀ (n : ℕ) (A : Layout P.M n N k l),
      P.Spare l A.board k → (Fintype.card A.Root:ℝ) ≤ n*R →
      (spec.atHeight g w).Good A

theorem clock (ready : P.Ready k N l δ) (integral : Penalty.earned P 1 ≤ 1)
    (r : ℕ) (hR : 0 < R) : Nonempty (Clock P k N l r R) := by
  obtain ⟨H,reg⟩ := uniform P k N
  have hH : 0 < H := Nat.cast_pos.mp (reg 1).positive
  have hb := zero_lt_one.trans_le (Neighborhood.bounds P N).1
  obtain ⟨U,c⟩ := constants H r hH _ R _ hb hR (positive (k:=k) (N:=N) (l:=l) P ready.pos)
  have pos : 0 < slack P k N l := slack_pos
  let γ := min (slack P k N l/2) (Pile.profit U.density U.h * U.α/2)
  have hγ : 0 < γ := lt_min (half_pos pos) c.gain
  obtain ⟨L,fuel⟩ := (Ledger.funding H hγ).exists
  have h : 0 < stop H/2 := by unfold stop; positivity
  obtain ⟨m,mesh⟩ := (Mesh.safe (H:=H) h (half_pos pos)).exists
  refine ⟨⟨⟨H,m,L,0,0,R,δ,γ⟩,U,rfl,c,?_,?_⟩⟩
  · filter_upwards [c.valid] with g a w
    exact a w m L δ γ (min_le_right ..)
  have p : 0 < post P k N l δ := div_pos (mul_pos Params.density_pos ready.pos) (by norm_num)
  obtain ⟨w₀,a⟩ := eventually_atTop.mp mesh
  refine ⟨w₀,?_⟩
  filter_upwards [eventually_gt_atTop 0,tiny ((H:ℝ)^3) (by norm_num : (0:ℝ)<1/4),
    tiny ((H:ℝ)^3) pos,tiny R p] with g hg e z d w y n A spare count
  exact ⟨ready,spare,count,reg n,hg,e,z,d,a w y,hγ,min_le_left ..,fuel,integral⟩

end Calibration

end AtgCheck.TagRoute
