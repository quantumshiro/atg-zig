import AtgCheck.IslandRamDirect

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Per-trace signs belong to {-1,0,1}. The absolute sum therefore
counts accepting traces, even for families whose signed sum vanishes. -/
lemma weight_unit (s : State) (a : Act) : |s.weight a| ≤ 1 := by
  cases a <;> simp [State.weight,apply_ite abs]
  split <;> simp

theorem unit (b : ℕ) (s : State) (c : Code) (t : Tape) : |run b s c t| ≤ 1 := by
  induction t generalizing s c with
  | nil => simp [run]
  | cons g t ih =>
    cases c with
    | nil => simp [run]
    | cons i c =>
      cases i with
      | accept => rw [run]; split <;> simp
      | reject => simp [run]
      | guess | branch _ =>
        rw [run]
        split
        · exact ih _ _
        simp
      | act a =>
        rw [run]
        split
        · rw [abs_mul]
          exact mul_le_one₀ (weight_unit s a) (abs_nonneg _) (ih _ _)
        simp

namespace Shape.Fits
variable {b steps : ℕ} {s : Shape b steps} {u : Link b steps}
  (h : s.Fits u)

theorem score_unit (g : s.Guess) : |h.score g| ≤ 1 := by
  unfold score Catalog.Fits.score
  split
  · rename_i ok
    rw [(Tag.checked _ _).mp ok]
    change |Bus.sign (((h.room g.1).machine.run (Fin.last _)).1.val)| ≤ _
    rw [((h.room g.1).follows (Fin.last _)).1,Device.recorded,Fin.val_last,u.result _ h.time]
    exact unit _ _ _ _
  simp

theorem paths :
    (∑ g, |h.score g|) = ((univ.filter (fun g => h.score g ≠ 0)).card:ℤ) := by
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro g _
  by_cases q : h.score g = 0
  · simp [q]
  simp only [ne_eq,q,not_false_eq_true,if_true]
  exact le_antisymm (h.score_unit g) (by have := abs_pos.mpr q; omega)
end Shape.Fits
end AtgCheck.IslandRam
