import AtgCheck.OrderToPaper

/-!
## Products with a bounded number of exceptional factors

The alphabet consists of supply restrictions and coordinate vectors.
Weighting each coordinate vector by a small positive factor gives an
exponential bound without choosing an order on either alphabet.
-/
noncomputable section
namespace AtgCheck.Paper.Sparse
open OAI.NumberTheory.HeckeWeil.Flats
open scoped Classical

variable {I X B : Type} [Fintype B]

def miss : Option I → ℕ
  | none => 1
  | some _ => 0

def tag : I ⊕ X → Option I
  | .inl i => some i
  | .inr _ => none

def rare (t : ℕ) (a : B → Option I) : Prop :=
  t * (∑ i, miss (a i)) ≤ Fintype.card B

abbrev Word (t : ℕ) (B I X : Type) [Fintype B] :=
  {a : B → I ⊕ X // rare t (fun j => tag (a j))}

def atom (w : I → X → ℚ) : I ⊕ X → X → ℚ
  | .inl i, x => w i x
  | .inr y, x => if y = x then 1 else 0

def vector (w : I → X → ℚ) {t : ℕ} (a : Word t B I X) (x : B → X) : ℚ :=
  ∏ j, atom w (a.val j) (x j)

lemma prod_two (a : B → ℤ) : (∏ j, (2:ℚ)^a j) = 2^(∑ j, a j) := by
  induction (Finset.univ : Finset B) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]

variable [Fintype I] [Fintype X] {t a : ℕ}

theorem count (hi : Fintype.card I ≤ 2^a) (hx : Fintype.card X ≤ 2^(a*t)) (B : Type)
    [Fintype B] : Fintype.card (Word t B I X) ≤ 2^((2*a+1)*Fintype.card B) := by
  let p := fun i : I ⊕ X => (2:ℚ)^(-((a*t*miss (tag i) : ℕ):ℤ))
  have pin (i : I) : p (.inl i) = 1 := by simp [p, tag, miss]
  have pout (x : X) : p (.inr x) = ((2:ℚ)^(a*t))⁻¹ := by
    simp only [p, tag, miss, mul_one, zpow_neg, zpow_natCast]
  have h : (∑ i, p i) ≤ (2:ℚ)^(a+1) := by
    rw [Fintype.sum_sum_type]
    simp only [pin, pout, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have e : (Fintype.card X:ℚ) * ((2:ℚ)^(a*t))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hx
    rw [pow_succ, mul_two]
    exact add_le_add (by exact_mod_cast hi) (e.trans (one_le_pow₀ (by norm_num)))
  let P := fun w : B → I ⊕ X => ∏ j, p (w j)
  have hp (w : B → I ⊕ X) : 0 ≤ P w := by unfold P p; positivity
  have hsum : (∑ w : Word t B I X, P w) ≤ (∑ w, P w) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun w => rare t fun j => tag (w j)) P]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp _)
  have hw (w : Word t B I X) : 1 ≤ (2:ℚ)^(a*Fintype.card B) * P w := by
    unfold P p
    rw [prod_two, Finset.sum_neg_distrib, ← Nat.cast_sum, ← Finset.mul_sum,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    have e := Nat.mul_le_mul_left a w.property
    rw [← Nat.mul_assoc] at e
    dsimp only at e
    exact one_le_zpow₀ (by norm_num) (by omega)
  have bound : (∑ w, P w) ≤ ((2:ℚ)^(a+1))^Fintype.card B := by
    unfold P
    rw [← Fintype.prod_sum (fun _ : B => p), Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by unfold p; positivity) h _
  have final := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hw w)
  rw [← Finset.mul_sum] at final
  replace final := final.trans (mul_le_mul_of_nonneg_left (hsum.trans bound) (by positivity))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← pow_mul, ← pow_add] at final
  rw [show a*Fintype.card B + (a+1)*Fintype.card B = (2*a+1)*Fintype.card B by ring] at final
  exact_mod_cast final

/-- A dual test vanishing on the sparse dictionary also vanishes when
the exceptional slots contain arbitrary vectors. -/
theorem vanish {w : I → X → ℚ} {f : (B → X) → ℚ}
    (kill : ∀ r : Word t B I X, ∑ x, f x * vector w r x = 0)
    (s : B → Option I) (hs : rare t s) (c : B → I → ℚ) (e : B → X → ℚ) :
    ∑ x : B → X, f x * ∏ j, (s j).elim (e j (x j)) (fun i => c j i * w i (x j)) = 0 := by
  let g : B → I ⊕ X → ℚ := fun j l => if tag l = s j then l.elim (c j) (e j) else 0
  have part (j : B) (x : X) :
      (s j).elim (e j x) (fun i => c j i * w i x) = ∑ l, g j l * atom w l x := by
    rw [Fintype.sum_sum_type]
    cases h : s j <;> simp [g, h, atom, tag, ite_mul, mul_ite]
  simp_rw [part, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  simp only [Finset.prod_mul_distrib, mul_left_comm (f _) (∏ j, g j _), ← Finset.mul_sum]
  by_cases h : (∏ j, g j (r j)) = 0
  · rw [h, zero_mul]
  have ht : (fun j => tag (r j)) = s := by
    funext j
    by_contra ne
    exact Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _) (if_neg ne)
  have hv := kill ⟨r, ht.symm ▸ hs⟩
  exact mul_eq_zero_of_right _ hv

end AtgCheck.Paper.Sparse
