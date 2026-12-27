import AtgCheck.PlatformLoopRoutes

/-! Charge the schedule to the reporting jobs, including padding.
The tape length and the combined fees are small on the J scale. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Balance Messages Filter
open scoped Classical

variable (b : Budget) {D : ℕ → ℕ}

theorem small (slow : Slow J (fun n => D n)) :
    Slow J (fun n => cost n (Socket.span b D n)) := by
  have m : Slow J (fun n => Socket.rows D n) := by
    simp only [Socket.rows,Nat.cast_add,Nat.cast_one]
    simpa only [Nat.cast_add,Nat.cast_one] using ((((exponent_bits.add exponent_bits).add
      (Slow.const J 1)).add slow).add (Slow.const J 1))
  have s : Slow J (fun n => Socket.span b D n) := by
    simp only [Socket.span,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    exact (Hslow b.K).mul (((Slow.const J 2).mul m).add (Slow.const J 1))
  simp only [cost,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (Slow.const J 412).mul ((Tslow.mul s).add (Slow.const J 2))

theorem caps (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, b.Caps (table b n (Socket.span b D n)) := by
  have sm := small b slow
  have bill := Tslow.mul sm
  filter_upwards [sm.bound (by norm_num : (0:ℝ)<0.6),
    (b.pins _ (Spare.slow sm b.A)).le,
    (Spare.slow bill b.A).le,(Spare.slow bill (b.A+(b.K-b.c))).le] with n h traffic work header
  let l := Socket.span b D n
  have sp : 0 < l := lt_of_lt_of_le (by omega : 0 < 2*Socket.rows D n+1) (Socket.enough b D n)
  have money : T n*cost n l ≤ e b.A n := by exact_mod_cast work
  have code : T n*cost n l ≤ b.D n := by exact_mod_cast header
  refine ⟨fun i d => ?_,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (limit b n l i d (Nat.le_of_dvd sp (Socket.block b D n)))).trans h
  · rw [←conserve _ (Prod.fst : Id b n → Fin (T n))]
    simp only [total,grouped,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul]
    have size : cost n l ≤ b.limit n := by exact_mod_cast traffic
    change 64*(T n*l) ≤ b.limit n
    unfold cost at size
    omega
  · change ((∑ i, fee b n l i:ℕ):ℝ) ≤ _
    rw [price]
    exact ((Nat.cast_le.mpr money).trans (b.base n)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (Nat.cast_nonneg _)))
  · change ((∑ i, fee b n l i:ℕ):ℝ) ≤ _
    rw [price]
    exact (Nat.cast_le.mpr code).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (Nat.cast_nonneg _)))

end AtgCheck.Feedback.Bridge.Dispatch.Loopback
