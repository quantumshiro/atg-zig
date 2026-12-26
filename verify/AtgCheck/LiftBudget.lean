import AtgCheck.LiftScale

/-! Explicit sufficient budgets for a single block. The number of groups
can depend on n. We freeze n before sending the repetition count to infinity. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {n k h q R l b j : ℕ}

def stride (q l : ℕ) := 4*(q+1)*l

def accuracy (q R l : ℕ) := 2 * stride q l * (R+q+q+2)

lemma positive (q l : ℕ) (hl : 0 < l) : 0 < stride q l := by
  unfold stride
  positivity

lemma fast (q R : ℕ) (hn : 0 < n) (hl : 0 < l) (b m : ℕ)
    (hm : b / stride q l < 2*m) :
    2*b + (q*n*b + (R*(b*n)+q*n*b)) < accuracy q R l * n * m := by
  have a := (Nat.div_lt_iff_lt_mul (positive q l hl)).mp hm
  have e := Nat.mul_lt_mul_of_pos_right a
    (show 0 < (R+q+q+2)*n by positivity)
  have ge := Nat.le_mul_of_pos_right b hn
  unfold accuracy
  nlinarith only [e,ge]

lemma overhead (hn : 8*l ≤ n) (hl : 0 < l) (j q : ℕ) :
    l*j + q*n*(l*j / stride q l) + (n/(4*l)+1)*(l*j) ≤ j*n := by
  let d := l*j / stride q l
  have e : 4*(q+1)*l*d ≤ l*j := Nat.mul_div_le (l*j) (stride q l)
  have bd : 4*q*d ≤ j := by
    apply Nat.le_of_mul_le_mul_left _ hl
    nlinarith only [e,Nat.zero_le (l*d)]
  have a : 4*(q*n*d) ≤ j*n := by
    calc
      _ = (4*q*d)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bd
  have u := Nat.mul_le_mul_right j (Nat.mul_div_le n (4*l))
  have v := Nat.mul_le_mul_right j hn
  change l*j + q*n*d + _ ≤ _
  nlinarith only [a,u,v]

lemma polynomial (C a k : ℕ) : ∀ᶠ b : ℕ in atTop, Family.factor C a b ^ k ≤ 2^b := by
  filter_upwards [poly_cost ((a+1)*k) (by norm_num : (0:ℝ)<1),eventually_ge_atTop C] with b h hb
  rw [one_mul,Real.rpow_natCast] at h
  have e : Family.factor C a b ^ k ≤ (b+1)^((a+1)*k) := by
    rw [pow_mul,pow_succ',Family.factor]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hb)) _
  exact e.trans (by exact_mod_cast h)

lemma count_bound {C a : ℕ} (hn : 8*l ≤ n) (hl : 0 < l)
    (hh : h+2 ≤ 2^(k*n+n/(4*l))) (j q : ℕ)
    (hc : Family.factor C a (l*j) ^ (h+1) ≤ 2^(l*j)) :
    Family.factor C a (l*j) ^ (h+1) * 2^(q*n*(l*j/stride q l)) *
        (2*(h+1)+1)^(l*j) ≤ 2^(j*n) * 2^(k*(l*j*n)) := by
  have g : 2*(h+1)+1 ≤ 2^(k*n+n/(4*l)+1) := by rw [pow_succ]; omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_left g (l*j))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := overhead hn hl j q
  nlinarith only [this]

variable {X S F : Type} [Fintype X] [Field F] [CharZero F]
  {L : Layout S X} {T : X → ℚ} {u : (Fin n → X) → F} {v : Obj ℚ S}
  {C a : ℕ}

/-- Both error models use the same count. A change of variables
b = l j keeps the extra selector exponent integral. -/
theorem ample (hv : v ≠ 0) (hx : Fintype.card X ≤ 2^q)
    (hn : 8*l ≤ n) (hl : 0 < l) (hh : h+2 ≤ 2^(k*n+n/(4*l)))
    (A : Family (L.pow n) u (v^n) (q*n) C a)
    (passes : ∀ (b : ℕ) (f : (Fin b → Fin n → X) → ℚ),
      (∀ x, Coeff (R*(b*n)) (f x)) →
      Kills f (A.bank (b/stride q l) Finset.univ (h+1)) →
      ∑ x, f x * ∏ i, tpow T n (x i) = 0) :
    ∃ᶠ m : ℕ in atTop, Offer L T v q k (l*m) (R*(l*m)) m := by
  apply frequently_atTop.mpr
  intro m
  obtain ⟨b,hb⟩ := eventually_atTop.mp (polynomial C a (h+1))
  let j := b+m
  refine ⟨j*n,le_trans (show m ≤ j by unfold j; omega)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n)),?_⟩
  rw [← mul_assoc]
  refine offer ?_ ?_ (passes (l*j))
  · have count := A.count_bank (power_card hx n) (Finset.univ : Finset (Fin (l*j)))
      (l*j/stride q l) (h+1)
    rw [Finset.card_univ,Fintype.card_fin] at count
    exact count.trans (count_bound hn hl hh j q
      (hb _ (le_trans (show b ≤ j by unfold j; omega) (Nat.le_mul_of_pos_left _ hl))))
  intro w hw
  have g := A.bank_buys (pow_ne_zero _ hv) _ _ hw
  rwa [Finset.card_univ,Fintype.card_fin] at g

end AtgCheck.Lift
