import AtgCheck.ThreeLetters

/-! The three letters are Z, L and G. The field norm sees two rows,
Z+G and L. Arithmetic grades are recorded for the individual letters. -/
noncomputable section
namespace AtgCheck.Barrier
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {K X : Type} [RCLike K] [Fintype X]
    {Y Z L G : X → K} {a b : ℝ}

def table (Z L G : X → K) (a : ℝ) (B Q : ℕ) : GradedSum Letter Bool X K where
  row i := decide (i = 1)
  a i := if i then 1-a else -a
  d := ![-(B:ℤ),-(B:ℤ),Q]
  val := ![Z,L,G]

omit [Fintype X] in
lemma rows (Z L G : X → K) (a : ℝ) (B Q : ℕ) :
    (table Z L G a B Q).rowSum false = Z+G ∧
    (table Z L G a B Q).rowSum true = L := by
  have h (r : Bool) : (table Z L G a B Q).rowSum r =
      ∑ i : Fin 3, if decide (i = 1) = r then (table Z L G a B Q).val i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (p := fun i => (table Z L G a B Q).row i = r)
      (by simp [table]) (table Z L G a B Q).val).symm
  rw [h,h,Fin.sum_univ_three,Fin.sum_univ_three]
  have h2 : (2:Fin 3) ≠ 1 := by decide
  have v2 : (table Z L G a B Q).val 2 = G := rfl
  simp [h2,v2]
  exact ⟨rfl,rfl⟩

lemma relative (h : Split Y Z L G a b) (hy : Y ≠ 0) :
    fro Y + 3 * fro L ≤ 2^a * fro Y := by
  have pos := fro_pos hy
  have xl := fro_nonneg L
  have cut := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 1 + 3*(fro L/fro Y) by positivity)).mp h.low
  rw [← mul_div_assoc,add_div' _ _ _ pos.ne'] at cut
  exact (div_le_iff₀ pos).mp (by simpa using cut)

omit [Fintype X] in
lemma fractions (h : Split Y Z L G a b) : 0 ≤ a ∧ 0 ≤ b := by
  have nonneg : 0 ≤ fro L / fro Y := div_nonneg (fro_nonneg _) (fro_nonneg _)
  refine ⟨(Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith)).trans h.low,?_⟩
  rcases h.high with ⟨_,rfl⟩|⟨d,B,Q,_,_,_,_,rfl⟩ <;> positivity

lemma controls (h : Split Y Z L G a b) (hy : Y ≠ 0) (B Q : ℕ) :
    ∑ r, 2^((table Z L G a B Q).a r) * fro ((table Z L G a B Q).rowSum r) ≤ fro Y := by
  rw [Fintype.sum_bool,(rows Z L G a B Q).1,(rows Z L G a B Q).2]
  change 2^(1-a) * fro L + 2^(-a) * fro (Z+G) ≤ _
  have f : fro (Z+G) ≤ fro Y + fro L := by
    rw [show Z+G = Y-L from by rw [h.add]; abel]
    exact fro_sub ..
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_mul_eq_mul_div,← div_eq_inv_mul,← add_div,
    div_le_iff₀ (by positivity)]
  linarith only [f,relative h hy]

lemma valid_table (h : Split Y Z L G a b) (hy : Y ≠ 0)
    {B Q : ℕ} {m : Mode} (hm : Valid m)
    (hz : ∀ i, Grade m (-(B:ℤ)) (Z i))
    (hl : ∀ i, Grade m (-(B:ℤ)) (L i))
    (hg : ∀ i, Grade m Q (G i)) :
    (table Z L G a B Q).Validates m B Y where
  radix := hm
  total := by
    rw [h.add]
    exact Fin.sum_univ_three _
  low := controls h hy B Q
  bottom i := by fin_cases i <;> simp [table]
  high i x := by
    fin_cases i
    · exact hz x
    · exact hl x
    · exact hg x

end AtgCheck.Barrier
