import AtgCheck.TagRouteFromGap
import AtgCheck.StageDescentFactory

/-! Choose a single dyadic scale and a single kit before descending.
All heights of every sufficiently large run can use that same kit.
The argument also enforces the growth requirement on κ W. -/
noncomputable section
namespace AtgCheck.TagRoute.Hardware
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open StageDescent.Series Filter
open scoped Classical Topology Real

variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}

def Covers (C : ClockFor K) (κ : ℝ) (L H m n : ℕ) :=
  ∀ g : ℕ, n^2 ≤ g → Enabled C L H m g (width κ g)

theorem covers (C : ClockFor K) {κ : ℝ} (positive : 0 < κ)
    {L H m w₀ : ℕ} (large : ∀ᶠ g : ℕ in atTop, ∀ w ≥ w₀, Enabled C L H m g w) :
    ∀ᶠ n : ℕ in atTop, Covers C κ L H m n := by
  obtain ⟨g₀,hg⟩ := eventually_atTop.mp large
  filter_upwards [eventually_ge_atTop g₀,eventually_ge_atTop w₀,eventually_ge_atTop 1]
    with n h w p g ge
  have ng : n ≤ g := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans ge
  apply hg g (h.trans ng)
  apply (w.trans ng).trans
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  have gp : (1:ℝ) ≤ g := by exact_mod_cast p.trans ng
  exact (Real.rpow_one _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le gp (by linarith))

omit [NeZero l] in
theorem scales {b : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) b) (p₀ : ℚ) (hp : 1 < p₀)
    {κ : ℝ} (positive : 0 < κ) (minimum : ℕ) :
    ∃ W : ℕ, minimum ≤ W ∧ 13 ≤ κ*W ∧ (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
          ∃ m, ∀ᶠ n in atTop, Covers C κ L H m n := by
  obtain ⟨j,a,h,jg⟩ := ((from_gap gap p₀ hp).and
    ((eventually_ge_atTop minimum).and (eventually_ge_atTop ⌈13/κ⌉₊))).exists
  have le := Nat.le_mul_of_pos_left j p₀.den_pos
  refine ⟨p₀.den*j,h.trans le,?_,a.1,?_⟩
  · rw [mul_comm,←div_le_iff₀ positive]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (jg.trans le))
  filter_upwards [a.2] with M hM
  obtain ⟨P,e,t,f,h,K,C,r⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,_,hc⟩ := r L H
  exact ⟨m,covers C positive hc⟩

end AtgCheck.TagRoute.Hardware
