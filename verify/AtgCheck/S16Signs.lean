import AtgCheck.S16Truncate

/-! Expanding the two kinds of differences yields ordinary products
of the three certified tensors. Overlapping masks contribute zero. -/
noncomputable section
namespace AtgCheck.Transfer.Power
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open scoped Classical
open Finset
variable {I K : Type} {t k : ℕ} {A e : ℝ}

def plus {X : Type*} (s e : Finset (Fin t)) (x y v : X) (i : Fin t) :=
  if i ∈ e then x else if i ∈ s then y else v

def minus {X : Type*} (s : Finset (Fin t)) (x v : X) (i : Fin t) :=
  if i ∈ s then x else v

def choose {X : Type*} (s e r : Finset (Fin t)) (x y v : X) (i : Fin t) :=
  if i ∈ r then minus s x v i else plus s e x y v i

lemma signs (u v : Fin t → I → ℂ) (m : Finset (Fin t)) :
    tensor (u + fun i => if i ∈ m then -v i else 0) =
      ∑ r ∈ m.powerset, ((-1:ℂ)^r.card) • tensor (fun i => if i ∈ r then v i else u i) := by
  rw [expand]
  let x (i : Fin t) := if i ∈ m then -v i else 0
  have sub : m.powerset ⊆ univ.powerset := powerset_mono.mpr (subset_univ _)
  have zero (r : Finset (Fin t)) (_ : r ∈ univ.powerset) (h : r ∉ m.powerset) :
      term u x r = 0 := by
    obtain ⟨i,hi,ne⟩ := not_subset.mp (mt mem_powerset.mpr h)
    funext z
    exact prod_eq_zero (mem_univ i) (by simp [x,hi,ne])
  rw [← sum_subset sub zero]
  refine sum_congr rfl fun r hr => ?_
  funext z
  have eq : ∀ i ∈ r, x i (z i) = (-1:ℂ)*v i (z i) := by
    intro i hi
    simp [x,mem_powerset.mp hr hi]
  simp only [term,tensor,Pi.smul_apply,smul_eq_mul,ite_apply,prod_ite,
    filter_not,filter_mem_eq_inter,univ_inter]
  rw [prod_congr rfl eq,prod_mul_distrib,prod_const,mul_assoc]

lemma signed_term (s e : Finset (Fin t)) (x y v : I → ℂ) :
    term (base s x y v) (residue s x v) e =
      ∑ r ∈ (s ∪ e).powerset, ((-1:ℂ)^r.card) • tensor (choose s e r x y v) := by
  have eq : (fun i => if i ∈ e then residue s x v i else base s x y v i) =
      plus s e x y v + (fun i => if i ∈ s ∪ e then -minus s x v i else 0) := by
    funext i
    by_cases h : i ∈ s <;> by_cases g : i ∈ e <;>
      simp [residue,base,plus,minus,h,g,sub_eq_add_neg]
  rw [term,eq,signs]
  rfl

abbrev Signs (s e : Mask t k) := ↥(s.val ∪ e.val).powerset
abbrev Word (t k : ℕ) := (p : Mask t k × Mask t k) × Signs p.1 p.2

instance nonempty (t k : ℕ) : Nonempty (Word t k) := by
  let m : Mask t k := ⟨∅,by simp⟩
  exact ⟨⟨(m,m),⟨∅,by simp⟩⟩⟩

def sign (j : Word t k) := (-1:ℂ)^j.2.val.card

def letter {X : Type*} (x y v : X) (j : Word t k) :=
  choose j.1.1.val j.1.2.val j.2.val x y v

theorem signed (t k : ℕ) (x y v : I → ℂ) :
    selected t k x y v = ∑ j : Word t k, sign j • tensor (letter x y v j) := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  unfold selected truncate
  simp_rw [signed_term]
  unfold letter sign
  rw [←sum_coe_sort]
  refine sum_congr rfl fun s _ => ?_
  rw [←sum_coe_sort]
  refine sum_congr rfl fun e _ => ?_
  rw [←sum_coe_sort]

lemma exceptions (s e : Mask t k) : (s.val ∪ e.val).card ≤ 2*k := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (member _ |>.mp s.property) (member _ |>.mp e.property))

lemma count_words (t k : ℕ) :
    Fintype.card (Word t k) ≤ ((small t k).card)^2 * 2^(2*k) := by
  rw [Fintype.card_sigma]
  have le (p : Mask t k × Mask t k) : Fintype.card (Signs p.1 p.2) ≤ 2^(2*k) := by
    rw [Fintype.card_coe,card_powerset]
    exact Nat.pow_le_pow_right (by decide) (exceptions p.1 p.2)
  apply (sum_le_sum (fun p _ => le p)).trans
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,smul_eq_mul,sq]

end AtgCheck.Transfer.Power
