import AtgCheck.TaskPanel

/-! Composing the §10.7 task contraction with the pathwise
substitutions and OpenAI's two-sided approximation relation. -/
noncomputable section
namespace AtgCheck.Tasks.Panel
open Finset Halving.Scale
open scoped Classical
open OAI.NumberTheory.HeckeWeil.Flats
variable {I B : Type} [Fintype I] [Fintype B]
variable (t : I → Term B)

abbrev Surviving := Σ i : I, {w : (t i).Wire // (t i).path w ≠ 0}
def result := ∑ i, (t i).signed
def number := ∑ i, (t i).population

theorem path_count : number t = (Fintype.card (Surviving t) : ℤ) := by
  rw [number,Fintype.card_sigma,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Term.paths,Fintype.card_subtype]

theorem enumerate : result t = ∑ i, ∑ w,
    (2:ℚ)^(t i).exponent * ((t i).path w:ℚ) := by
  simp only [result,Term.signed,Term.flatten,Int.cast_sum,mul_sum]

theorem path_budget {w e : ℕ} (width : ∀ i, (t i).width ≤ w)
    (choices : Fintype.card I ≤ 2^e) : Fintype.card (Surviving t) ≤ 2^(w+e) := by
  have per (i : I) : (t i).population ≤ (2:ℤ)^w :=
    (t i).cost.trans (pow_le_pow_right₀ (by norm_num) (width i))
  have bound := sum_le_card_nsmul univ (fun i => (t i).population) _ (fun i _ => per i)
  rw [← number, path_count,card_univ,nsmul_eq_mul] at bound
  have h : Fintype.card (Surviving t) ≤ Fintype.card I * 2^w := by exact_mod_cast bound
  rw [add_comm,pow_add]
  exact h.trans (Nat.mul_le_mul_right _ choices)

open Substitution
variable {n z : ℕ}

/-- The finite path and error conclusions apply to the same task
sum. Substitution certificates concern the *entire* output entry. -/
theorem verify (f : ℕ → ℚ) (count : n ≤ power z)
    (p : ℕ → Substitution.Parameters) (prec : ∀ i<n, (p i).z=2*z)
    (size : ℕ → ℕ) (paths : ∀ i, Fin (size i) → Path (p i))
    (amount : ∀ i, Fin (size i) → ℤ)
    (input : ∀ i<n, f i=contract (paths i) (amount i) Path.exactValue)
    (output : ∀ i<n, f (i+1)=contract (paths i) (amount i) Path.kept)
    (budget : ∀ i<n, (∑ j, |(amount i j:ℝ)|) ≤ (2:ℝ)^((p i).b*(p i).U))
    (link : f n=result t) {w e : ℕ} (width : ∀ i, (t i).width ≤ w)
    (choices : Fintype.card I ≤ 2^e) :
    Near z (f 0) (∑ i, ∑ w, (2:ℚ)^(t i).exponent * ((t i).path w:ℚ)) ∧
      number t ≤ (2:ℤ)^(w+e) := by
  constructor
  · rw [← enumerate,← link]
    exact contraction f count p prec size paths amount input output budget
  · rw [path_count]
    exact_mod_cast path_budget t width choices

end AtgCheck.Tasks.Panel
