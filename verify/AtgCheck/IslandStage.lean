import AtgCheck.IslandMenu

/-! The initial comparison used in a descent. Coefficients stay
outside the product when the local selectors are grouped into cells. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Tasks.Panel StageDescent
open OAI.NumberTheory.HeckeWeil.Flats
variable {I : Type} [Fintype I] {z d r : ℕ} (p : I → Descriptor d r)
abbrev Setting := Σ i, (p i).Local
def panel (w : Setting p) := (p w.1).term w.2
def stage := ∑ i, (p i).value
def population := ∑ i, (p i).count

lemma exact_sum : stage p = result (panel p) := by
  rw [stage,result,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (p i).evaluate

lemma exact_paths : population p = number (panel p) := by
  rw [population,number,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (p i).population

lemma bridge {x y : ℚ} (h : Near z x y) : Close z z x y := by
  obtain ⟨u,h⟩ := h
  refine ⟨(2:ℝ)^z * u,⟨u,by norm_num⟩,?_⟩
  rw [Real.norm_eq_abs]
  rw [zpow_neg,zpow_natCast] at h
  have cast := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at cast
  exact cast

theorem initial {x : ℚ} (h : Near z x (result (panel p))) {w b : ℕ}
    (size : ∀ i, (panel p i).width ≤ w)
    (bound : Fintype.card (Setting p) ≤ 2^b) :
    Close z z x (stage p) ∧ population p ≤ (2:ℤ)^(w+b) := by
  rw [exact_sum,exact_paths,path_count]
  refine ⟨bridge h,?_⟩
  exact_mod_cast path_budget (panel p) size bound

end AtgCheck.Islands
