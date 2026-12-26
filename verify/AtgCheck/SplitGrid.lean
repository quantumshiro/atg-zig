import AtgCheck.SplitAlphabet

/-! Reduce both error modes to one validated table. Modulo a proper
power of the radix, no integral multiple can approximate 1 within 1. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {K X : Type} [RCLike K] [Fintype X]
    {Y Z L G : X → K} {a b : ℝ}

omit [Fintype X] in
lemma high_gap (h : Split Y Z L G a b) (x : X) : 1 ≤ ‖1-G x‖ := by
  rcases h.high with ⟨e,_⟩|⟨d,B,Q,hd,hq,_,grid,_⟩
  · simp [e]
  by_cases eq : G x = 0
  · simp [eq]
  have lo := (grid x).norm eq
  rw [zpow_natCast] at lo
  have mid : (d:ℝ) ≤ (d:ℝ)^Q :=
    le_self_pow₀ (Valid.one_lt hd).le hq
  have hi := norm_sub_norm_le (G x) (1:K)
  rw [norm_one,norm_sub_rev] at hi
  linarith only [lo,mid,hi,Valid.two_le hd]

lemma nonzero (h : Split Y Z L G a b) (hy : Y ≠ 0)
    (bin : ∀ i, Y i = 0 ∨ Y i = 1) : Z ≠ 0 := by
  intro zero
  have row (x) : ‖Y x‖ ≤ ‖L x‖ := by
    rcases bin x with e|e
    · simp [e]
    have hv := congrFun h.add x
    simp [e,zero] at hv
    rw [e,norm_one,eq_sub_of_add_eq hv.symm]
    exact high_gap h x
  have mass : fro Y ≤ fro L := by
    apply le_of_sq_le_sq _ (fro_nonneg _)
    rw [fro_sq,fro_sq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (row i) _
  have lt : a < 1 := by linarith only [h.pos,(fractions h).2]
  have exp : (2:ℝ)^a < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) lt
  linarith only [mass,relative h hy,mul_lt_mul_of_pos_right exp (fro_pos hy),fro_nonneg Y]

lemma validated (h : Split Y Z L G a b) (hy : Y ≠ 0) (bin : ∀ i, Y i = 0 ∨ Y i = 1) :
    ∃ (m : Mode) (B Q : ℕ), Q ≠ 0 ∧ b = B / (B + Q : ℝ) ∧
      (table Z L G a B Q).Validates m B Y := by
  rcases h.high with ⟨z,no⟩|⟨d,B,Q,hd,hq,hz,hg,prop⟩
  · refine ⟨none,0,1,one_ne_zero,by simp [no],valid_table h hy trivial ?_ ?_ ?_⟩
    · intro _; simp [Grade]
    · intro _; simp [Grade]
    · intro i; exact fun _ => congrFun z i
  refine ⟨some d,B,Q,hq,prop,valid_table h hy hd hz ?_ hg⟩
  intro i
  have hyi : Grid d 0 (Y i) := by
    rcases bin i with e|e
    · rw [e]; exact Grid.zero
    rw [e]; exact Grid.one
  have hv := congrFun h.add i
  simp only [Pi.add_apply] at hv
  have e : L i = Y i - Z i - G i := by rw [hv]; abel
  rw [e]
  exact ((hyi.weaken hd (show -(B:ℤ) ≤ 0 by omega)).sub (hz i)).sub
    ((hg i).weaken hd (by omega))

end AtgCheck.Barrier
