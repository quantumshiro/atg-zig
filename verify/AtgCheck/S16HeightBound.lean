import AtgCheck.S16HeightMap

/-! Size of sums of products. Finite places take the maximum,
so the term count is charged only once, at infinity. -/
noncomputable section
namespace AtgCheck.Transfer.Height
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

variable {S L T : Type} [Fintype I] [Fintype S] [Fintype L] [Fintype T]
  [NumberField K] {x : I → K} {y : S → K} {c : T → K}


lemma at_most {v : Place K} {A : ℝ} (h : 0 ≤ A)
    (e : ∀ i, v.abv (x i) ≤ (2:ℝ)^A) : bitsAt x v ≤ A := by
  rw [bitsAt,Real.logb_le_iff_le_rpow (by norm_num) (pos ..)]
  exact Height.sup (Real.one_le_rpow (by norm_num) h) e

theorem debt_bound
    (e : ∀ v : FinPlace K, ∀ i, v.abv (c i) ≤ maximum x (.fin v)^t * maximum y (.fin v)^l) :
    debt c ≤ t*debt x + l*debt y := by
  let s := (support c ∪ support x) ∪ support y
  rw [debt_sum c (show support c ⊆ s from subset_union_left.trans subset_union_left),
    debt_sum x (show support x ⊆ s from subset_union_right.trans subset_union_left),
    debt_sum y (show support y ⊆ s from subset_union_right),mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm (t:ℝ),mul_left_comm (l:ℝ),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Place.weight_pos _).le
  apply at_most (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg ..))
    (mul_nonneg (Nat.cast_nonneg _) (nonneg ..)))
  intro i
  rw [Real.rpow_add (by norm_num),mul_comm (t:ℝ),mul_comm (l:ℝ),
    Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),exp,exp]
  exact e v i

theorem size_bound [Nonempty L] {z : T → L → K} (eq : ∀ i, c i = ∑ j, z i j)
    (le : ∀ v : Place K, ∀ i j, v.abv (z i j) ≤ maximum x v^t * maximum y v^l) :
    size c ≤ t*size x + l*size y + Real.logb 2 (Fintype.card L) := by
  have debt : debt c ≤ t*debt x + l*debt y := by
    apply debt_bound
    intro v i
    rw [eq]
    apply (v.isNonarchimedean.apply_sum_le_sup univ_nonempty).trans
    exact sup'_le _ _ fun j _ => le (.fin v) i j
  have inf : infinity c ≤ t*infinity x + l*infinity y + Real.logb 2 (Fintype.card L) := by
    apply sup'_le
    intro w _
    let v : Place K := .inf w
    have pos : 1 ≤ (Fintype.card L:ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_trans (b:=t*bitsAt x v+l*bitsAt y v+Real.logb 2 (Fintype.card L))
    · apply at_most
      · exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg ..))
          (mul_nonneg (Nat.cast_nonneg _) (nonneg ..))) (Real.logb_nonneg (by norm_num) pos)
      intro i
      rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),mul_comm (t:ℝ),
        mul_comm (l:ℝ),Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),
        exp,exp,Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le pos),eq]
      apply (AbsoluteValue.sum_le _ _ _).trans
      apply (sum_le_sum (fun j _ => le v i j)).trans
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    gcongr
    · exact to_infinity _ _
    · exact to_infinity _ _
  unfold size
  linarith

end AtgCheck.Transfer.Height
