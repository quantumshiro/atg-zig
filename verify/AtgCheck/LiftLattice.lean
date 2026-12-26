import AtgCheck.LiftBank

/-! Elementary rational lattice estimates for the lifting argument.
No bound on the size of a divisible error is used. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {I : Type} {D d e h b p H : ℕ} {x y : ℚ}

def Whole (x : ℚ) := ∃ z : ℤ, x = z

def Clears (D h : ℕ) (x : ℚ) := Whole ((D:ℚ)^h * x)

def Divides (D h : ℕ) (x : ℚ) := ∃ z : ℤ, x = (D:ℚ)^h * z

lemma Whole.mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u*v,(Int.cast_mul _ _).symm⟩

lemma Whole.sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u-v,(Int.cast_sub _ _).symm⟩

lemma Whole.neg (hx : Whole x) : Whole (-x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨-u,(Int.cast_neg _).symm⟩

lemma Whole.pow (D h : ℕ) : Whole ((D:ℚ)^h) := ⟨(D:ℤ)^h, by simp⟩

lemma Whole.sum (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  rw [← Finset.sum_coe_sort]
  choose z eq using fun i : s => h i.val i.property
  exact ⟨∑ i, z i,by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ => eq i⟩

lemma Whole.prod (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Whole (f i)) : Whole (∏ i ∈ s, f i) := by
  rw [← Finset.prod_coe_sort]
  choose z eq using fun i : s => h i.val i.property
  exact ⟨∏ i, z i,by rw [Int.cast_prod]; exact Finset.prod_congr rfl fun i _ => eq i⟩

lemma Whole.small (hx : Whole x) (h : |x| < 1) : x = 0 := by
  obtain ⟨u,rfl⟩ := hx
  have a : |u| < 1 := by exact_mod_cast h
  rw [abs_lt] at a
  exact_mod_cast (show u = 0 by omega)

lemma Whole.clears (hx : Whole x) : Clears D h x := (Whole.pow D h).mul hx

lemma Clears.sub (hx : Clears D h x) (hy : Clears D h y) : Clears D h (x-y) := by
  unfold Clears
  rw [mul_sub]
  exact Whole.sub hx hy

lemma Clears.mono (hx : Clears D d x) (h : d ≤ e) : Clears D e x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Clears
  rw [pow_add,mul_right_comm]
  exact Whole.mul hx (Whole.pow D s)

lemma Clears.mul_right (hx : Clears D h x) (hy : Whole y) : Clears D h (x*y) := by
  unfold Clears
  rw [← mul_assoc]
  exact Whole.mul hx hy

lemma Clears.mul_left (hx : Whole x) (hy : Clears D h y) : Clears D h (x*y) := by
  rw [mul_comm]
  exact hy.mul_right hx

lemma Clears.sum (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Clears D d (f i)) :
    Clears D d (∑ i ∈ s, f i) := by
  unfold Clears
  rw [Finset.mul_sum]
  exact Whole.sum s h

lemma Clears.prod (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Clears D d (f i)) :
    Clears D (d*s.card) (∏ i ∈ s, f i) := by
  have z := Whole.prod s (f := fun i => (D:ℚ)^d * f i) h
  rwa [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul] at z

lemma Divides.whole (hx : Divides D h x) : Whole x := by
  obtain ⟨u,rfl⟩ := hx
  exact (Whole.pow D h).mul ⟨u,rfl⟩

lemma Divides.zero : Divides D h 0 := ⟨0,by simp⟩

lemma Divides.mono (hx : Divides D e x) (h : d ≤ e) : Divides D d x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨u,rfl⟩ := hx
  exact ⟨(D:ℤ)^s*u,by simp [pow_add,mul_assoc]⟩

lemma Divides.mul_right (hx : Divides D h x) (hy : Whole y) : Divides D h (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u*v,by simp [mul_assoc]⟩

lemma Divides.sum (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Divides D d (f i)) :
    Divides D d (∑ i ∈ s, f i) := by
  rw [← Finset.sum_coe_sort]
  choose z eq using fun i : s => h i.val i.property
  refine ⟨∑ i, z i,?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => eq i

lemma Divides.prod (s : Finset I) {f : I → ℚ} (h : ∀ i ∈ s, Divides D d (f i)) :
    Divides D (d*s.card) (∏ i ∈ s, f i) := by
  rw [← Finset.prod_coe_sort]
  choose z eq using fun i : s => h i.val i.property
  refine ⟨∏ i, z i,?_⟩
  rw [Int.cast_prod, pow_mul, ← Fintype.card_coe (s := s), ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => eq i

lemma Divides.small (hd : 2 ≤ D) (hx : Divides D e x) (bound : |x| ≤ 2^H)
    (he : H < e) : x = 0 := by
  obtain ⟨u,rfl⟩ := hx
  by_cases hu : u = 0
  · simp [hu]
  have a : (1:ℚ) ≤ |(u:ℚ)| := by exact_mod_cast Int.one_le_abs hu
  have g : (2:ℚ)^H < D^e := (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) he).trans_le
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) e)
  rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ D^e by positivity)] at bound
  exact False.elim (g.not_ge ((le_mul_of_one_le_right (by positivity) a).trans bound))


lemma abs_sum_le [Fintype I] (hi : Fintype.card I ≤ 2^p) {f : I → ℚ}
    (h : ∀ i, |f i| ≤ 2^H) : |∑ i, f i| ≤ 2^(p+H) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

lemma Clears.vanish (hd : 2 ≤ D) (hx : Clears D b x)
    (he : b + H < e) (tiny : |(D:ℚ)^e * x| ≤ 2^H) : x = 0 := by
  have pos : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have g : (2:ℚ)^H < D^(e-b) :=
    (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) (by omega : H < e-b)).trans_le
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)
  have z : |(D:ℚ)^b*x| < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ D^(e-b))
    rw [mul_one,← abs_of_pos (show (0:ℚ) < D^(e-b) by positivity),← abs_mul,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel (show b ≤ e by omega), abs_of_pos (show (0:ℚ) < D^(e-b) by positivity)]
    exact tiny.trans_lt g
  exact (mul_eq_zero.mp (Whole.small hx z)).resolve_left (by positivity)

lemma tiny_prod {N : I → ℚ} (s : Finset I) (h : ∀ i, |(D:ℚ)^d * N i| ≤ 1) :
    |(D:ℚ)^(d*s.card) * ∏ i ∈ s, N i| ≤ 1 := by
  have e := Finset.prod_le_prod (s := s) (fun i _ => abs_nonneg _) (fun i _ => h i)
  simpa only [← Finset.abs_prod,Finset.prod_mul_distrib,Finset.prod_const,← pow_mul, one_pow]
    using e

lemma tuple_count {X B : Type} [Fintype X] [Fintype B] (hx : Fintype.card X ≤ 2^p) :
    Fintype.card (B → X) ≤ 2^(p*Fintype.card B) := by
  rw [Fintype.card_fun,pow_mul]
  exact Nat.pow_le_pow_left hx _

lemma clear_sum {X B : Type} [Fintype X] [Fintype B] (hd : 2 ≤ D) (hx : Fintype.card X ≤ 2^p)
    {N : X → ℚ} (hn : ∀ i, |(D:ℚ)^d * N i| ≤ 1)
    {f E : (B → X) → ℚ} (hf : ∀ x, |f x| ≤ 2^H) (hE : ∀ x, |E x| ≤ 1)
    {s : Finset B} (he : b + (p*Fintype.card B + H) < d*s.card)
    (h : Clears D b (∑ x, f x * E x * ∏ i ∈ s, N (x i))) :
    ∑ x, f x * E x * ∏ i ∈ s, N (x i) = 0 := by
  refine h.vanish hd he ?_
  rw [Finset.mul_sum]
  apply abs_sum_le (tuple_count hx)
  intro x
  rw [mul_left_comm,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (tiny_prod s (N := fun i => N (x i))
    (fun i => hn _))).trans ((mul_le_of_le_one_right (abs_nonneg _) (hE _)).trans (hf _))

end AtgCheck.Lift
