import AtgCheck.IslandBudget

/-! Select the processor constants directly from the paper's bounds
on bit width and the number of steps. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Filter StageDescent.Series Tag.Cost

def ratio (d : ℕ) := max 10 (2*d)
structure Early (A n : ℕ) : Prop where
  positive : 8 ≤ h n
  room : 2*((A+10)*n) ≤ h n

variable {A n : ℕ} {κ : ℝ}
theorem eventual (A : ℕ) : ∀ᶠ n in atTop, Early A n := by
  filter_upwards [before (2*(A+10)),eventually_ge_atTop (8:ℕ)] with n u v
  exact ⟨v.trans (Nat.lt_two_pow_self.le),by linarith only [u]⟩

lemma Early.first_bound (e : Early A n) :
    (A+10)*n ≤ h n ∧ 4 ≤ first A n ∧ h n ≤ 2*first A n := by
  have := e.positive
  have := e.room
  unfold first
  omega

theorem compatible (e : Early A n) (hk : 0≤κ) {d : ℕ} {p : Processor}
    (small : 5 ≤ p.b) (size : p.b ≤ d*h n) (limit : p.instructions ≤ V n ^ 3) :
    p.Suitable (first A n) (word A n κ) (ratio d) := by
  obtain ⟨_,g,t⟩ := e.first_bound
  have u : 10 ≤ ratio d := le_max_left ..
  have gt : 1 ≤ (first A n:ℝ) := by exact_mod_cast (show 1 ≤ first A n by omega)
  refine ⟨g,small,?_,by omega,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    exact Real.self_le_rpow_of_one_le gt (by linarith)
  · apply size.trans
    exact (Nat.mul_le_mul_left d t).trans (by
      rw [←mul_assoc,mul_comm d];exact Nat.mul_le_mul_right _ (le_max_right ..))
  rw [Processor.rows]
  apply max_le
  · exact Nat.le_pow (by omega)
  have z := (p.records.trans (Nat.mul_le_mul_left _ limit))
  unfold V at z
  rw [←pow_mul] at z ⊢
  apply z.trans
  rw [show (4:ℕ)=2^2 by decide,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left (first A n) u
  omega

end AtgCheck.Islands
