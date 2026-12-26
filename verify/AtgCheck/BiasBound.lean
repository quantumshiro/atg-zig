import AtgCheck.SignWeights

/-! Uniform list length and an integral bias check for every column. -/
noncomputable section
namespace AtgCheck.Bias
open Finset
open scoped BigOperators Classical
variable {A I : Type} [Fintype I] [Fintype A] {t : ℝ}
  {χ : I → A → ℝ} {i : I} {l : List A}

def count (r h : ℕ) := 6*r*r*(h+1)
def Good (r : ℕ) (χ : I → A → ℝ) (l : List A) :=
  ∀ i, |(l.map (χ i)).sum| * r ≤ l.length

omit [Fintype A] in
theorem envelope (h : Signs χ) (ht : |t|≤1/4) (i : I) :
    Real.exp (t*|(l.map (χ i)).sum|-4/3*t^2*l.length) ≤ total t χ l := by
  have p (j) := lower h ht j l
  have q (j) := lower h (show |-t|≤1/4 by rwa [abs_neg]) j l
  have a (j) : 0 ≤ weight t (χ j) l := (Real.exp_pos _).le.trans (p j)
  have b (j) : 0 ≤ weight (-t) (χ j) l := (Real.exp_pos _).le.trans (q j)
  apply le_trans _ (single_le_sum (f:=fun j => weight t (χ j) l+weight (-t) (χ j) l)
    (fun j _ => add_nonneg (a j) (b j)) (mem_univ i))
  rcases le_total 0 (l.map (χ i)).sum with f|f
  · rw [abs_of_nonneg f]
    exact (p i).trans (le_add_of_nonneg_right (b i))
  · rw [abs_of_nonpos f,mul_neg,← neg_mul]
    apply le_trans _ (le_add_of_nonneg_left (a i))
    simpa only [neg_sq] using q i

variable {r h : ℕ}

omit [Fintype A] in
theorem uniform (r2 : 2≤r) (hc : Fintype.card I ≤ 2^h)
    (ok : Signs χ) (n : l.length = count r h)
    (bd : total (1/(2*r)) χ l ≤ 2*Fintype.card I) : Good r χ l := by
  have rp : (2:ℝ) ≤ r := by exact_mod_cast r2
  have pos : (0:ℝ)<r := by linarith
  have hp : |1/(2*(r:ℝ))| ≤ 1/4 := by
    rw [abs_of_pos (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  intro i
  have small : (2:ℝ)*Fintype.card I ≤ Real.exp (h+1) := by
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : ((Fintype.card I):ℝ) ≤ 2^h := by exact_mod_cast hc
    rw [Real.exp_add,← mul_one (h:ℝ),Real.exp_nat_mul]
    exact (mul_le_mul h1 (h2.trans (pow_le_pow_left₀ (by norm_num) h1 h))
      (by positivity) (by positivity)).trans_eq (mul_comm ..)
  have val := Real.exp_le_exp.mp ((envelope ok hp i).trans (bd.trans small))
  rw [n,count] at val ⊢
  push_cast at val ⊢
  field_simp at val
  linarith [mul_le_mul_of_nonneg_right val pos.le]

theorem list [Nonempty A] (r2 : 2≤r) (hc : Fintype.card I ≤ 2^h)
    (ok : Signs χ) (balance : Unbiased χ) :
    ∃ l, List.length l = count r h ∧ Good r χ l := by
  have rp : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  obtain ⟨l,hl,bd⟩ := build balance (by positivity : 0≤1/(2*(r:ℝ))) (count r h)
  exact ⟨l,hl,uniform r2 hc ok hl bd⟩

end AtgCheck.Bias
