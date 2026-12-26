import AtgCheck.HighestMask

/-! Exact greedy rule at the unnormalized integer scale. The list
may stop early on any prefix passing all integer bias checks. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

open AtgCheck.Bias
variable {h r : ℕ}

def units (r : ℕ) (b : Test h) (l : List (Sample h)) : ℝ :=
  (l.map fun a => 2*(r:ℝ)+nonconstant b a).prod -
    (l.map fun a => 2*(r:ℝ)-nonconstant b a).prod

def buildGreedy (r h : ℕ) : ℕ → List (Sample h)
  | 0 => []
  | n+1 => let l := buildGreedy r h n; greedy (fun b => units r b l) :: l

lemma raw (hr : 0<r) (l : List (Sample h)) (b : Test h) :
    units r b l = (2*r:ℝ)^l.length *
    (weight (1/(2*r)) (nonconstant b) l - weight (-(1/(2*r))) (nonconstant b) l) := by
  have hr' : (0:ℝ) < r := by positivity
  have pos (f : Sample h → ℝ) (s : ℝ) :
      (l.map fun a => 2*(r:ℝ)+s*f a).prod = (2*r:ℝ)^l.length *
        weight (s/(2*r)) f l := by
    induction l with
    | nil => simp [weight]
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ]
      simp only [weight,List.map_cons,List.prod_cons]
      field_simp
  unfold units
  have p := pos (nonconstant b) 1
  have q := pos (nonconstant b) (-1)
  simp only [one_mul,neg_mul,← sub_eq_add_neg,neg_div] at p q
  rw [p,q,mul_sub]

theorem score (hr : 0<r) (l : List (Sample h)) :
    test (1/(2*r)) nonconstant l (greedy (fun b => units r b l)) ≤ 0 := by
  have e := nonpositive (fun b => units r b l)
  simp only [raw hr,mul_assoc,← mul_sum] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(2*r)^l.length by positivity)
  rw [mul_zero]
  simp only [test,raw hr]
  exact e

theorem greedy_score (hr : 0<r) (h n : ℕ) :
    (buildGreedy r h n).length = n ∧
    total (1/(2*r)) nonconstant (buildGreedy r h n) ≤ 2*Fintype.card (Test h) := by
  induction n with
  | zero =>
    simp [buildGreedy,total,weight]
    linarith
  | succ n ih =>
    rw [buildGreedy]
    constructor
    · simp [ih.1]
    · rw [update]
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (score hr _))).trans ih.2

theorem short (hr : 2≤r) (h : ℕ) :
    Good r nonconstant (buildGreedy r h (count r h)) := by
  obtain ⟨hl,hb⟩ := greedy_score (by omega : 0<r) h (count r h)
  refine uniform (h:=h) hr ?_ signs hl hb
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
    (by simp [Bits,ZMod.card])

end AtgCheck.Walsh
