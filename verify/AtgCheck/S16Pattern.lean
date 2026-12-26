import AtgCheck.S16PrimeSpecialize

/-! A polynomial of degree at most D is a sum of words of length D.
The padding letter contributes the constant one. We choose one word
per monomial, so no coefficient is divided by a multinomial. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}


def exponent : Letter m → Fin m →₀ ℕ
  | none => 0
  | some i => Finsupp.single i 1

def content (w : Pattern m D) := ∑ i, exponent (w i)

def length (e : Fin m →₀ ℕ) := e.sum fun _ k => k

lemma bound_content (w : Pattern m D) (j : Fin m) : content w j ≤ D := by
  rw [content,Finsupp.finsetSum_apply]
  have e (l : Letter m) : exponent l j ≤ 1 := by
    cases l <;> simp [exponent,Finsupp.single_apply]
    split <;> simp
  exact (sum_le_sum (fun i _ => e (w i))).trans_eq (by simp)

lemma content_eval (w : Pattern m D) (x : Fin m → K) :
    (content w).prod (fun j k => x j ^ k) = monomial x w := by
  rw [content,←Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
  apply prod_congr rfl
  intro i _
  cases w i with
  | none => simp [exponent,letter]
  | some i => rw [exponent,Finsupp.prod_single_index (h:=fun j k => x j ^ k) (pow_zero _),pow_one]; rfl

lemma zeros (D : ℕ) : content (fun _ : Fin D => (none : Letter m)) = 0 := by
  simp [content,exponent]

theorem pad {e : Fin m →₀ ℕ} (h : length e ≤ D) : ∃ w : Pattern m D, content w = e := by
  induction D generalizing e with
  | zero =>
    suffices e = 0 from ⟨_,(zeros 0).trans this.symm⟩
    ext i
    unfold length at h
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact Nat.eq_zero_of_le_zero ((single_le_sum (fun j _ => Nat.zero_le (e j)) (mem_univ i)).trans h)
  | succ D ih =>
    by_cases hn : e = 0
    · exact ⟨_,(zeros _).trans hn.symm⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hn (Finsupp.ext h)
    let v := e - Finsupp.single i 1
    have eq : Finsupp.single i 1 + v = e := by
      exact add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    have eLen : 1 + length v = length e := by
      conv => rhs;rw [←eq,length,Finsupp.sum_add_index' (by simp) (by simp),
        Finsupp.sum_single_index rfl]
      rfl
    obtain ⟨w,hw⟩ := ih (show length v ≤ D by omega)
    refine ⟨Fin.cons (some i) w,?_⟩
    rw [content,Fin.sum_univ_succ]
    simpa [exponent,content] using (show Finsupp.single i 1 + content w = e by rw [hw,eq])

def code (D : ℕ) (e : Fin m →₀ ℕ) : Pattern m D :=
  if h : length e ≤ D then (pad h).choose else fun _ => none

lemma code_ok {e : Fin m →₀ ℕ} (h : length e ≤ D) : content (code D e) = e := by
  rw [code,dif_pos h]
  exact (pad h).choose_spec

end AtgCheck.Transfer.Chart
