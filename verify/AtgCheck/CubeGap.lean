import AtgCheck.SpatialLaws
import AtgCheck.Flats
import OAI.NumberTheory.HeckeWeil.Flats.Euc.Gain

/-! The line and the uniform maximum-distance gap of Proposition 5.7.
The implication is proved using only the conditional exclusion theorem,
without eliminating the hypothesis using all-dimensional existence. -/
noncomputable section
namespace AtgCheck.Box
open OAI.NumberTheory.HeckeWeil.Flats
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
local instance : Laws := Laws.hwAssembled

theorem line : ∃ p : Price ℚ ℝ, p.d = dist ∧ IsModRates (fun x => p x) :=
  ⟨selectPrice ℝ,selected_distance ℝ,selected_modular ℝ⟩

private lemma width (k : ℕ) (s t : Finset (Fin k)) :
    dist (Euc.corner s) (Euc.corner t) ≤ (k:ℝ)+1 := by
  have c : ((symmDiff s t).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  nlinarith [Euc.corner_sq s t]

private lemma unsquare {x y B ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cap : y ≤ B)
    (near : |x-y| ≤ min 1 (ε/(2*B+1))) : |x^2-y^2| ≤ ε := by
  have a := le_trans near (min_le_left _ _)
  have b := le_trans near (min_le_right _ _)
  have f : 0 < 2*B+1 := by linarith
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul,abs_of_nonneg (show 0 ≤ x+y by linarith)]
  have e : x+y ≤ 2*B+1 := by linarith [le_abs_self (x-y)]
  exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans ((le_div_iff₀ f).mp b)

theorem exclusion (k : ℕ) (missing : ¬ Euc.Flat k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : Type} (p : Rates ℚ S), IsModRates p →
      ∀ f : Finset (Fin k) → S, ∃ s t,
        δ < |p.d (f s) (f t) - dist (Euc.corner s) (Euc.corner t)| := by
  obtain ⟨ε,pos,gap⟩ := Euc.exclusion missing
  refine ⟨min 1 (ε/(2*((k:ℝ)+1)+1)),by positivity,?_⟩
  intro S p h f
  let q : Price ℚ S := ⟨_,(MenuPoint.system p).mpr h⟩
  by_contra! all
  apply gap (q.pull f)
  intro s t
  unfold Euc.hop
  rw [Price.d_pull, ← Euc.corner_sq]
  exact unsquare (q.d_nonneg _ _) dist_nonneg (width k s t) (all s t)

/-- Exact strict comparison of distances using only their squares.
The sign test before squaring is essential. -/
lemma gap_iff {x y r : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hr : 0 ≤ r) :
    r < |x-y| ↔ 0 < x^2-y^2-r^2 ∧ 4*r^2*y^2 < (x^2-y^2-r^2)^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), lt_sub_iff_add_lt,
    ← sq_lt_sq₀ (add_nonneg hr hy) (hy.trans hxy)]
  have s : (r+y)^2 < x^2 ↔ 2*r*y < x^2-y^2-r^2 := by constructor <;> intro <;> linarith
  rw [s,show 4*r^2*y^2 = (2*r*y)^2 by ring]
  have h : 0 ≤ 2*r*y := by positivity
  exact ⟨fun e => ⟨h.trans_lt e,(sq_lt_sq₀ h (h.trans e.le)).mpr e⟩,
    fun e => (sq_lt_sq₀ h e.1.le).mp e.2⟩

end AtgCheck.Box
