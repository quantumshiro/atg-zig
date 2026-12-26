import AtgCheck.Dosage

/-! Ordered contributor lists. Repetition of an old position is allowed.
The two constants control list lengths and total use separately. -/
noncomputable section
namespace AtgCheck.Dose
open Finset
open scoped Classical
variable {I J K L P : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype P]
  {c d a b m U : ℝ} {u : J → K → I} {v : L → P → J}
  {x : I → ℝ} {y : J → ℝ} {z : L → ℝ}

def Uses (u : J → K → I) (c : ℝ) :=
  ∀ f : I → ℝ, (∀ i, 0≤f i) → (∑ j, ∑ k, f (u j k)) ≤ c*∑ i, f i

def Local (u : J → K → I) (a m : ℝ) (x : I → ℝ) (y : J → ℝ) :=
  ∀ j, y j ≤ a*(m+∑ k, x (u j k))

def join (u : J → K → I) (v : L → P → J) (l : L) (p : P × K) := u (v l p.1) p.2

lemma counted (h : ∀ i, ((univ.filter fun t : J × K => u t.1 t.2 = i).card:ℝ) ≤ c) :
    Uses u c := by
  intro f pos
  rw [← Fintype.sum_prod_type (fun t : J × K => f (u t.1 t.2)),
    ← sum_fiberwise_of_maps_to' (g:=fun t : J × K => u t.1 t.2)
      (t:=univ) (fun _ _ => mem_univ _) f,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h i) (pos i)

theorem Uses.joined (f : Uses u c) (g : Uses v d) (hd : 0≤d) : Uses (join u v) (d*c) := by
  intro t h
  simp only [join,Fintype.sum_prod_type,mul_assoc]
  exact (g (fun j => ∑ k, t (u j k)) (fun _ => sum_nonneg fun _ _ => h _)).trans
    (mul_le_mul_of_nonneg_left (f _ h) hd)

omit [Fintype I] [Fintype J] [Fintype L] in
theorem Local.joined (f : Local u a m x y) (g : Local v b m y z)
    (ha : 0≤a) (hb : 0≤b) (hm : 0≤m) (hx : ∀ i, 0 ≤ x i) :
    Local (join u v) (b*(1+a*Fintype.card P+a)) m x z := by
  intro l
  apply (g l).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  simp only [join,Fintype.sum_prod_type]
  have s := sum_le_sum (s:=univ) (fun p _ => f (v l p))
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at s
  have nn : 0≤∑ p, ∑ k, x (u (v l p) k) := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hx _
  linarith [mul_nonneg ha hm,mul_nonneg (mul_nonneg ha
    (Nat.cast_nonneg (Fintype.card P) (α:=ℝ))) nn]

omit [Fintype I] [Fintype J] in
theorem peak (h : Local u a m x y) (ha : 0≤a) (hm : m≤U) (hx : ∀ i, x i ≤ U) (j : J) :
    y j ≤ a*(1+Fintype.card K)*U := by
  have s := sum_le_sum (s:=univ) (fun k _ => hx (u j k))
  rw [sum_const,card_univ,nsmul_eq_mul] at s
  exact (h j).trans ((mul_le_mul_of_nonneg_left (add_le_add hm s) ha).trans_eq (by ring))

def excess (x U : ℝ) := max (x-U) 0

theorem moments (f : Uses u c) (h : ∀ j, y j ≤ a*∑ k, x (u j k)) (hy : ∀ j, 0≤y j) :
    (∑ j, y j^2) ≤ a^2*Fintype.card K*c*∑ i, x i^2 := by
  have t (j) : y j^2 ≤ (a^2*Fintype.card K)*∑ k, x (u j k)^2 := by
    refine (pow_le_pow_left₀ (hy j) (h j) 2).trans ?_
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun k => x (u j k))
  have b := sum_le_sum (s:=univ) (fun j _ => t j)
  rw [← mul_sum] at b
  rw [mul_assoc (a^2*Fintype.card K)]
  exact b.trans (mul_le_mul_of_nonneg_left (f (fun i => x i^2)
    (fun _ => sq_nonneg _)) (by positivity))

end AtgCheck.Dose
