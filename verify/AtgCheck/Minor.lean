import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-! The divisibility half of the minor argument in Theorem 2.1. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem determinant_rows (A : Matrix ι ι ℂ) (d : ι → ℤ)
    (ha : ∀ i j, DivBy (A i j) (d i)) : DivBy A.det (∑ i, d i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine DivBy.sum fun σ _ => ?_
  have hsign : DivBy (((Equiv.Perm.sign σ : ℤ) : ℂ)) 0 :=
    ⟨(Equiv.Perm.sign σ : ℤ), by simp⟩
  have hprod : DivBy (∏ i, A i (σ i)) (∑ i, d i) :=
    DivBy.prod fun i _ => ha i (σ i)
  simpa using hsign.mul hprod

def mixed (X Y : Matrix ι ι ℂ) (s : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of (s.piecewise X Y)

theorem determinant_expand (X Y : Matrix ι ι ℂ) :
    (X+Y).det = ∑ s : Finset ι, (mixed X Y s).det :=
  Matrix.detRowAlternating.toMultilinearMap.map_add_univ X Y

theorem selected_rank (X Y : Matrix ι ι ℂ) (s : Finset ι)
    (hn : (mixed X Y s).det ≠ 0) : s.card ≤ X.rank := by
  have hlin := Matrix.linearIndependent_rows_of_det_ne_zero hn
  have hs : LinearIndependent ℂ (X.submatrix (fun i : s => i.val) id).row := by
    have he : (X.submatrix (fun i : s => i.val) id).row =
        (mixed X Y s).row ∘ (fun i : s => i.val) := by
      ext i j
      change X i.val j = (s.piecewise (fun k => X k) (fun k => Y k)) i.val j
      simp [Finset.piecewise, i.property]
    rw [he]
    exact hlin.comp (fun i : s => i.val) Subtype.val_injective
  have h := X.rank_submatrix_le (fun i : s => i.val) id
  rw [hs.rank_matrix, Fintype.card_coe] at h
  exact h

/-- For an arbitrary square minor. R may be a rank bound from the whole
flattening. The conclusion also works if the perturbed minor is singular. -/
theorem minor_divisibility (Z G : Matrix ι ι ℂ) (q b R : ℕ)
    (hr : Z.rank ≤ R) (hz : ∀ i j, DivBy (Z i j) (-(b:ℤ)))
    (hg : ∀ i j, DivBy (G i j) q) :
    DivBy (Z+G).det ((q:ℤ)*Fintype.card ι - ((q:ℤ)+b)*R) := by
  rw [determinant_expand]
  apply DivBy.sum
  intro s _
  by_cases hn : (mixed Z G s).det = 0
  · rw [hn]
    exact DivBy.zero _
  have hs : (s.card:ℤ) ≤ R := by exact_mod_cast (selected_rank Z G s hn).trans hr
  let d : ι → ℤ := fun i => q - if i ∈ s then (q:ℤ)+b else 0
  have hd : ∀ i j, DivBy (mixed Z G s i j) (d i) := by
    intro i j
    by_cases hi : i ∈ s
    · simpa [mixed, Finset.piecewise, hi, d] using hz i j
    · simpa [mixed, Finset.piecewise, hi, d] using hg i j
  apply (determinant_rows _ _ hd).mono
  have hsum : ∑ i, d i = (q:ℤ)*Fintype.card ι - ((q:ℤ)+b)*s.card := by
    simp [d, Finset.sum_sub_distrib, mul_comm]
  rw [hsum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs (by positivity)) _

end
end AtgCheck

namespace AtgCheck
open OAI.NumberTheory.Transcendence.Tensor.Robust

theorem odd_nondivisible (e c : ℤ) :
    ¬ DivBy ((2:ℂ)^e * ((2*c+1:ℤ):ℂ)) (e+1) := by
  rintro ⟨a,ha⟩
  rw [zpow_add₀ (by norm_num : (2:ℂ) ≠ 0), zpow_one, mul_assoc] at ha
  have h := mul_left_cancel₀ (zpow_ne_zero e (by norm_num : (2:ℂ) ≠ 0)) ha
  have he : 2*c+1 = 2*a := by exact_mod_cast h
  omega

/-- Exact inequality used to obtain rank_proof.Result.minor_lower.
The integer c is an explicit witness to the odd part of the determinant. -/
theorem minor_rank_bound {ι : Type} [Fintype ι] [DecidableEq ι] (Z G : Matrix ι ι ℂ)
    (q b : ℕ) (e c : ℤ)
    (hz : ∀ i j, DivBy (Z i j) (-(b:ℤ))) (hg : ∀ i j, DivBy (G i j) q)
    (hd : (Z+G).det = 2^e * ((2*c+1:ℤ):ℂ)) :
    (q:ℤ)*Fintype.card ι - e ≤ ((q:ℤ)+b)*Z.rank := by
  by_contra! h
  have hdiv := minor_divisibility Z G q b Z.rank le_rfl hz hg
  rw [hd] at hdiv
  apply odd_nondivisible e c
  apply hdiv.mono
  linarith

/-- Use a submatrix of any rectangular flattening. -/
theorem flattening_rank_bound {A B ι : Type} [Fintype B] [Fintype ι] [DecidableEq ι]
    (Z G : Matrix A B ℂ) (rows : ι → A) (cols : ι → B)
    (q b : ℕ) (e c : ℤ)
    (hz : ∀ i j, DivBy (Z i j) (-(b:ℤ))) (hg : ∀ i j, DivBy (G i j) q)
    (hd : ((Z+G).submatrix rows cols).det = 2^e * ((2*c+1:ℤ):ℂ)) :
    (q:ℤ)*Fintype.card ι - e ≤ ((q:ℤ)+b)*Z.rank := by
  have h := minor_rank_bound (Z.submatrix rows cols) (G.submatrix rows cols) q b e c
    (fun i j => hz (rows i) (cols j)) (fun i j => hg (rows i) (cols j)) hd
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Z.rank_submatrix_le rows cols)
    (by positivity))
end AtgCheck
