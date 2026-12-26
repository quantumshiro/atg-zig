import AtgCheck.LoadTail

/-! A deterministic alternative to sampling the shear list in (10.6).
At each extension the sum of the two multiplicative weights for all
tests together can be held below its initial value. -/
noncomputable section
namespace AtgCheck.Bias
open Finset
open scoped BigOperators Classical
variable {A I : Type} [Fintype I] [Fintype A] {t : ℝ}
  {χ : I → A → ℝ} {i : I} {l : List A}

def Signs (χ : I → A → ℝ) : Prop := ∀ i a, χ i a = 1 ∨ χ i a = -1
def Unbiased (χ : I → A → ℝ) : Prop := ∀ i, (𝔼 a, χ i a) = 0
def weight (t : ℝ) (f : A → ℝ) (l : List A) := (l.map fun a => 1+t*f a).prod
def total (t : ℝ) (χ : I → A → ℝ) (l : List A) :=
  ∑ i, (weight t (χ i) l + weight (-t) (χ i) l)
def test (t : ℝ) (χ : I → A → ℝ) (l : List A) (a : A) :=
  ∑ i, (weight t (χ i) l - weight (-t) (χ i) l) * χ i a

omit [Fintype A] in
theorem update (a : A) :
    total t χ (a::l) = total t χ l + t * test t χ l a := by
  simp only [total,test,weight,List.map_cons,List.prod_cons,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem choice [Nonempty A] (h : Unbiased χ) (t : ℝ) (l : List A) :
    ∃ a, test t χ l a ≤ 0 := by
  have e : (𝔼 a, test t χ l a) = 0 := by
    unfold test
    rw [expect_sum_comm]
    simp only [← mul_expect,h _,mul_zero,sum_const_zero]
  obtain ⟨a,_,ha⟩ := exists_le_of_expect_le univ_nonempty e.le
  exact ⟨a,ha⟩

theorem build [Nonempty A] (h : Unbiased χ) (ht : 0≤t) (n : ℕ) :
    ∃ l, List.length l = n ∧ total t χ l ≤ 2*Fintype.card I := by
  induction n with
  | zero =>
    refine ⟨[],rfl,?_⟩
    simp [total,weight]
    linarith
  | succ n ih =>
    obtain ⟨l,hl,small⟩ := ih
    obtain ⟨a,neg⟩ := choice h t l
    exact ⟨a::l,by simp [hl],by rw [update];linarith [mul_nonpos_of_nonneg_of_nonpos ht neg]⟩

theorem log_term {x : ℝ} (hx : -1/4 ≤ x) : Real.exp (x-4/3*x^2) ≤ 1+x := by
  have p : 0 < 1+x := by linarith
  apply (Real.le_log_iff_exp_le p).mp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos p)
  field_simp
  linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+4*x by linarith)]

omit [Fintype A] [Fintype I] in
theorem lower (h : Signs χ) (ht : |t| ≤ 1/4) (i : I) (l : List A) :
    Real.exp (t*(l.map (χ i)).sum - 4/3*t^2*l.length) ≤ weight t (χ i) l := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have p : -1/4 ≤ t*χ i a := by
      rcases h i a with s|s <;> rw [s] <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
    have v := log_term p
    have e : (t*χ i a)^2=t^2 := by rcases h i a with s|s <;> rw [s] <;> ring
    rw [e] at v
    have q := mul_le_mul v ih (Real.exp_pos _).le (by linarith)
    rw [← Real.exp_add] at q
    simp only [weight,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one]
    exact le_trans (le_of_eq (congrArg Real.exp (by ring))) q

end AtgCheck.Bias
