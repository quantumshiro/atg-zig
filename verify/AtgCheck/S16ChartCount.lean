import AtgCheck.S16ChartBudget

/-! Cardinality of the collected coefficient and sampling grids.
The logarithmic overhead is independent of the power exponent. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor Growth
variable [NumberField K] [NumberField K₀] [Fintype I] [NeZero h]
  {C : Rules K₀ n m b h W} {τ : K₀ →+* K} {f : Family I K m D}
  {R F₀ L Q : ℝ}

variable {s : Finset (FinPlace K)} {p : ℕ}

def slots (s : Finset (FinPlace K)) (n b U : ℕ) :=
  Fintype.card (Prime.Terms s (Columns n b U) (Columns n b U))

def overhead (K : Type) [Field K] [NumberField K] (n b : ℕ) (L : ℝ) :=
  2*Real.logb 2 (finrank ℚ K) + 2*(n*L + Real.logb 2 (b+1))

lemma columns (n b U : ℕ) : Fintype.card (Columns n b U) = (U+1)^n*(b+1) := by
  simp [Columns,Grid,Nodes]

theorem slot_bound (hp : p.Prime) (over : ∀ v ∈ s, v.resPrime.val = p)
    (ne : s.Nonempty) (log : Real.logb 2 (2*((D:ℝ)+2)) ≤ L) :
    Real.logb 2 (slots s n b D) ≤ overhead K n b L := by
  have degree : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have positive : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have e : Real.logb 2 (s.card:ℝ) ≤ Real.logb 2 (finrank ℚ K) :=
    Real.logb_le_logb_of_le (by norm_num) positive (by exact_mod_cast Prime.count_le hp over)
  have u : Real.logb 2 ((D:ℝ)+1) ≤ L := (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (by linarith [Nat.cast_nonneg (α:=ℝ) D] : (D:ℝ)+1 ≤ 2*(D+2))).trans log
  simp only [slots,Prime.Terms,Fintype.card_prod,Fintype.card_coe,Trace.Emb,Embeddings.card,
    card_grid,Nodes,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  repeat rw [Real.logb_mul (by positivity) (by positivity)]
  rw [Real.logb_pow]
  unfold overhead
  linarith only [e,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n)]

def logarithm (j Q : ℝ) (W : ℕ) := 2 + j + Real.logb 2 (Q+1) + Real.logb 2 (W+1)

lemma log_bound {j : ℝ} (power : (t:ℝ)+1 ≤ (2:ℝ)^j) (d : (D:ℝ) ≤ Q)
    (high : 1 ≤ Q) :
    Real.logb 2 (2*(((t*D*W:ℕ):ℝ)+2)) ≤ logarithm j Q W := by
  have h : 0 < (2:ℝ)^j := by positivity
  have tq : (t:ℝ)*D*(W:ℝ) ≤ (2:ℝ)^j*(Q+1)*((W:ℝ)+1) := by
    have a : (t:ℝ) ≤ (2:ℝ)^j := by linarith
    have b : (D:ℝ) ≤ Q+1 := by linarith
    exact mul_le_mul (mul_le_mul a b (Nat.cast_nonneg _) h.le)
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
      (mul_nonneg h.le (by linarith))
  have e : 2 ≤ (2:ℝ)^j*(Q+1)*((W:ℝ)+1) := by
    have a : 1 ≤ (2:ℝ)^j := by linarith [Nat.cast_nonneg (α:=ℝ) t]
    exact le_trans (by linarith : 2 ≤ Q+1)
      ((le_mul_of_one_le_left (by linarith) a).trans
        (le_mul_of_one_le_right (mul_nonneg h.le (by linarith)) (by simp)))
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),logarithm,
    Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < Q+1),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  norm_num
  linarith only [tq,e]

end AtgCheck.Transfer.Chart
