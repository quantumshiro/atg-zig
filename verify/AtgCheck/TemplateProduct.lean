import AtgCheck.WireTemplates

/-! Corollary 5.11. Both cutoffs can be chosen independently. Summing
over the high flags before bounding the discarded low part is essential. -/
noncomputable section
namespace AtgCheck.Templates
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Paper
open scoped Classical

structure Entry (L H M w : ℕ) (x z G l : ℚ) : Prop where
  bound : |x| ≤ 1
  identity : x = z+G+l
  small : |l| ≤ 2^(-(↑(L*w):ℤ))
  high : Ent (H*w:ℕ) G
  cleared : Ent (-↑((L+M)*w)) l

variable {L H M n : ℕ} {x z G l : ℚ}

lemma Entry.ordinary (e : Entry L H M n x z G l) (u : Coeff 0 x) :
    Ent (-↑((L+M)*n)) z := by
  obtain ⟨a,ha⟩ := (Ent.whole u.whole).mono (show -↑((L+M)*n) ≤ (0:ℤ) by omega)
  obtain ⟨b,hb⟩ := e.high.mono (show -↑((L+M)*n) ≤ (↑(H*n):ℤ) by omega)
  obtain ⟨c,hc⟩ := e.cleared
  refine ⟨a-b-c,?_⟩
  rw [Int.cast_sub,Int.cast_sub,mul_sub,mul_sub,← ha,← hb,← hc,e.identity]
  ring

lemma Entry.other (e : Entry L H M n x z G l) : |z+G| ≤ 2 := by
  have b : |l| ≤ 1 := e.small.trans
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  rw [show z+G = x-l by rw [e.identity];ring]
  exact (abs_sub _ _).trans (by linarith [e.bound])

lemma Valid.entry {S X : Type} [Fintype S] {B : Layout S X} {g z G l : X → ℚ}
    {A : Set (Obj ℚ S)} {q : ℕ} {b : ℝ} (v : Valid B g A q n (M*n) (L*n) (H*n) b z G l)
    (y : X) (u : Coeff 0 (g y)) : Entry L H M n (g y) (z y) (G y) (l y) := by
  refine ⟨by simpa using u.bound,v.exact_sum _,v.low_bound _,v.high_ent _,?_⟩
  obtain ⟨J,_,f,d,_,t,r,s⟩ := v.low_digits
  rw [s,add_mul]
  apply Ent.sum
  intro j
  obtain ⟨p,_,c,h⟩ := t j
  rw [h]
  exact (Ent.power.mul (Ent.whole (Coeff.prod_zero (fun i => c i y)).whole)).mono
    (by have := (r j).1; omega)

namespace Batch
variable {I : Type} [Fintype I] (w : I → ℕ) (z G l : I → ℚ)

def weight (f : I → Bool) : ℕ := ∑ i, if f i then w i else 0

def outer (i : I) (a : Bool) : ℚ := if a then l i else z i + G i

def inner (i : I) (a b : Bool) : ℚ :=
  if a then (if b then 0 else l i) else (if b then G i else z i)

def retained (a b : (I → Bool) → Prop) : ℚ :=
  ∑ f : I → Bool, if a f then
    (∑ g : I → Bool, if b g then ∏ i, inner z G l i (f i) (g i) else 0)
    else 0

def rejectedLow (a : (I → Bool) → Prop) : ℚ :=
  ∑ f : I → Bool, if a f then 0 else ∏ i, outer z G l i (f i)

def rejectedHigh (a b : (I → Bool) → Prop) : ℚ :=
  ∑ f : I → Bool, if a f then
    (∑ g : I → Bool, if b g then 0 else ∏ i, inner z G l i (f i) (g i))
    else 0

theorem decompose (a b : (I → Bool) → Prop) :
    (∏ i, (z i+G i+l i)) = retained z G l a b + rejectedHigh z G l a b + rejectedLow z G l a := by
  have e (i : I) : z i + G i + l i = ∑ s, outer z G l i s := by
    rw [Fintype.sum_bool]
    simp [outer,add_comm (l i)]
  have e' (i : I) (s : Bool) : outer z G l i s = ∑ t, inner z G l i s t := by
    rw [Fintype.sum_bool]
    cases s <;> simp [outer,inner,add_comm]
  simp_rw [e,Fintype.prod_sum]
  unfold retained rejectedHigh rejectedLow
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : a f
  · simp only [if_pos h,add_zero,e',Fintype.prod_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hi : b g <;> simp [hi]
  · simp [h]

variable {w z G l} {x : I → ℚ} {B : ℕ}

lemma boundLow (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (size : Fintype.card I ≤ B) (a : (I → Bool) → Prop) (d : ℕ)
    (large : ∀ f, ¬a f → d ≤ L*weight w f) :
    |rejectedLow z G l a| ≤ (2:ℚ)^((2:ℤ)*B-d) := by
  have c : Nat.clog 2 (Nat.card (I → Bool)) ≤ B := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.pow_le_pow_right (by decide) size)
  apply abs_sum_bits_int (a := (B:ℤ)-↑d) _ (by omega)
  intro f
  by_cases h : a f
  · simp only [if_pos h,abs_zero]; positivity
  rw [if_neg h, Finset.abs_prod]
  have each (i : I) : |outer z G l i (f i)| ≤
      (2:ℚ)^((1:ℤ)-↑(L*(if f i then w i else 0))) := by
    cases h : f i
    · simpa [outer] using (e i).other
    · exact (e i).small.trans (pow2_zmono (by simp))
  refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => each i)).trans ?_
  rw [Sparse.prod_two,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,← Nat.cast_sum,← Finset.mul_sum]
  have le := large f h
  apply pow2_zmono
  unfold weight at le
  omega

private lemma ent_prod (f : I → ℚ) (u : I → ℤ) (e : ∀ i, Ent (u i) (f i)) :
    Ent (∑ i, u i) (∏ i, f i) := by
  choose d hd using e
  refine ⟨∏ i, d i,?_⟩
  simp only [hd,Int.cast_prod,Finset.prod_mul_distrib,Sparse.prod_two]

lemma boundHigh (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (u : ∀ i, Coeff 0 (x i)) (mass : ∑ i, w i ≤ B) (a b : (I → Bool) → Prop) (d : ℕ)
    (large : ∀ f, ¬b f → d ≤ H*weight w f) :
    Ent (↑d - (↑((L+M)*B):ℤ)) (rejectedHigh z G l a b) := by
  apply Ent.sum
  intro f
  split
  · apply Ent.sum
    intro g
    split
    · exact Ent.zero
    rename_i t
    let k := fun i => (↑(H * (if g i then w i else 0)) : ℤ) - ↑((L+M)*w i)
    have each (i : I) : Ent (k i) (inner z G l i (f i) (g i)) := by
      unfold k inner
      cases f i <;> cases g i <;> simp only [Bool.false_eq_true, if_false,if_true,mul_zero,
        Nat.cast_zero,zero_sub]
      · exact (e i).ordinary (u i)
      · exact (e i).high.mono (by omega)
      · exact (e i).cleared
      · exact Ent.zero
    refine (ent_prod _ k each).mono ?_
    simp only [k,Finset.sum_sub_distrib,← Nat.cast_sum,← Finset.mul_sum]
    have left := large g t
    have right := Nat.mul_le_mul_left (L+M) mass
    unfold weight at left
    omega
  · exact Ent.zero


variable (w z G l)

def kept (a b : ℕ) := retained z G l (fun f => weight w f ≤ a) (fun g => weight w g ≤ b)
def low (a : ℕ) := rejectedLow z G l (fun f => weight w f ≤ a)
def high (a b : ℕ) := rejectedHigh z G l (fun f => weight w f ≤ a) (fun g => weight w g ≤ b)

theorem split (a b : ℕ) :
    (∏ i, (z i+G i+l i)) = kept w z G l a b + high w z G l a b + low w z G l a :=
  decompose z G l _ _

variable {w z G l}

lemma low_bound (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (size : Fintype.card I ≤ B) (a : ℕ) :
    |low w z G l a| ≤ (2:ℚ)^((2:ℤ)*B-L*(a+1:ℕ)) :=
  boundLow e size (fun f => weight w f ≤ a) _ fun _ h => Nat.mul_le_mul_left _ (Nat.lt_of_not_ge h)

lemma high_bound (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (u : ∀ i, Coeff 0 (x i)) (mass : ∑ i, w i ≤ B) (a b : ℕ) :
    Ent (↑(H*(b+1)) - (↑((L+M)*B):ℤ)) (high w z G l a b) :=
  boundHigh e u mass (fun f => weight w f ≤ a) (fun g => weight w g ≤ b) _
    fun _ h => Nat.mul_le_mul_left _ (Nat.lt_of_not_ge h)

/-- Integer cutoffs give slightly stronger exponents. -/
theorem integer (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (u : ∀ i, Coeff 0 (x i)) (pw : ∀ i, 0 < w i) (mass : ∑ i, w i ≤ B) (a b : ℕ) :
    (∏ i, x i) = kept w z G l a b + high w z G l a b + low w z G l a ∧
    |low w z G l a| ≤ (2:ℚ)^((2:ℤ)*B-L*(a+1:ℕ)) ∧
    Ent (↑(H*(b+1)) - (↑((L+M)*B):ℤ)) (high w z G l a b) := by
  have size : Fintype.card I ≤ B := by
    have c := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := w)
      (fun i _ => pw i)
    exact (by simpa using c : Fintype.card I ≤ ∑ i, w i).trans mass
  refine ⟨?_,low_bound e size a,high_bound e u mass a b⟩
  simp_rw [fun i => (e i).identity]
  exact split w z G l a b

/-- Corollary 5.11 with exactly the real exponents in the paper.
The estimate actually holds at both endpoints of the cutoff interval. -/
theorem product (e : ∀ i, Entry L H M (w i) (x i) (z i) (G i) (l i))
    (u : ∀ i, Coeff 0 (x i)) (pw : ∀ i, 0 < w i) (mass : ∑ i, w i ≤ B)
    (α : ℝ) :
    let b := ⌊α*B⌋₊
    (∏ i, x i) = kept w z G l b b + high w z G l b b + low w z G l b ∧
    |(low w z G l b:ℝ)| ≤ (2:ℝ)^((2-α*L)*B) ∧
    Ent ⌈(α*H-L-M)*B⌉ (high w z G l b b) := by
  let b := ⌊α*B⌋₊
  obtain ⟨total,lo,hi⟩ := integer e u pw mass b b
  have h : α*B < (b:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨total,?_,hi.mono (Int.ceil_le.mpr ?_)⟩
  · have a := (Rat.cast_le (K := ℝ)).mpr lo
    rw [Rat.cast_abs,Rat.cast_zpow,Rat.cast_ofNat,← Real.rpow_intCast] at a
    refine a.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h.le (show (0:ℝ) ≤ L by positivity)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left h.le (show (0:ℝ) ≤ H by positivity)]

end Batch
end AtgCheck.Templates
