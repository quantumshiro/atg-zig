import AtgCheck.SplitGrid

/-! The number of rows is 4^n and one agreeing row suffices to
lower bound the norm of the ideal tensor. -/
noncomputable section
namespace AtgCheck.Poles
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology


variable {E K : Type} [NormedAddCommGroup E] [RCLike K] {b : Bundle E}
  {n : ℕ} {Z G : b.Index → K}

lemma mass (h : Opposite E b) (hn : n = Fintype.card b.J) :
    Fintype.card b.Index = 2^(2*n) := by
  have k (j : b.J) : Fintype.card (b.P j → b.A j) = 2^2 := by
    rw [Fintype.card_fun,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,(h.1 j).1,(h.1 j).2.1]
  unfold Bundle.Index
  rw [Fintype.card_pi]
  simp [k,hn,pow_mul]

omit [NormedAddCommGroup E] in
lemma unit_size (b : Bundle E) : 1 ≤ fro (b.Y K) := by
  obtain ⟨i,e⟩ := b.unit K
  simpa [e] using coord_fro (b.Y K) i

omit [NormedAddCommGroup E] in
lemma nonzero (hn : 1 ≤ n) (hg : ∀ i, Grid 2 (4*n : ℕ) (G i))
    (hl : ∀ i, ‖b.Y K i - Z i - G i‖ ≤ ((2:ℝ)^(4*n))⁻¹) : Z ≠ 0 := by
  intro ez
  obtain ⟨i,e⟩ := b.unit K
  have low := hl i
  rw [e,ez,Pi.zero_apply,sub_zero] at low
  have power : 2 ≤ (2:ℝ)^(4*n) := le_self_pow₀ (by norm_num) (by omega)
  have small := low.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  by_cases g : G i = 0
  · simp [g] at small
  have lo := (hg i).norm g
  rw [zpow_natCast] at lo
  have hi := norm_sub_norm_le (G i) (1:K)
  rw [norm_one,norm_sub_rev] at hi
  norm_num at lo
  linarith only [lo,power,hi,small]

lemma relative (h : Opposite E b) (hn : n = Fintype.card b.J)
    (L : b.Index → K) (low : ∀ i, ‖L i‖ ≤ ((2:ℝ)^(4*n))⁻¹) :
    fro L / fro (b.Y K) ≤ ((2:ℝ)^(3*n))⁻¹ := by
  apply (div_le_self (fro_nonneg L) (unit_size b)).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [fro_sq]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (low i) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,mass h hn,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show 4*n=n+3*n by omega,pow_add,mul_comm 2 n,pow_mul (2:ℝ) n 2]
  field_simp

end AtgCheck.Poles
