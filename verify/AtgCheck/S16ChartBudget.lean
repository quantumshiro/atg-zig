import AtgCheck.S16Recovery

/-! An explicit common multiple of Q paying the coefficient height,
the scalar lifts, the unpowered values, and every interpolation row. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor Growth
variable [NumberField K] [NumberField K₀] [Fintype I] [NeZero h]
  {C : Rules K₀ n m b h W} {τ : K₀ →+* K} {f : Family I K m D}
  {R F₀ L Q : ℝ}


def cost (t W : ℕ) (F₀ R L : ℝ) :=
  (2+t*F₀+t*R) + (1+F₀+2*R) + (R*(t*W+1)*L+R+R*t)

structure Bounds (D t W : ℕ) (Q F₀ R L : ℝ) : Prop where
  degree : (D:ℝ) ≤ Q
  high : 1 ≤ Q
  allowance : 0 ≤ F₀
  fixed : 0 ≤ R
  logarithm : Real.logb 2 (2*(((t*D*W:ℕ):ℝ)+2)) ≤ L

lemma scaled_degree (d : (D:ℝ) ≤ Q) :
    (((t*D:ℕ):ℝ)) ≤ Q*t := by
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)

lemma log_positive : 0 ≤ Real.logb 2 (2*((D:ℝ)+2)) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) D])

lemma Bounds.nonneg (u : Bounds D t W Q F₀ R L) : 0 ≤ cost t W F₀ R L := by
  have := u.fixed
  have := u.allowance
  have := log_positive.trans u.logarithm
  unfold cost
  positivity

lemma Bounds.pays (u : Bounds D t W Q F₀ R L) :
    Q*(2+t*F₀+t*R) ≤ Q*cost t W F₀ R L ∧
    Q*(1+F₀+2*R) ≤ Q*cost t W F₀ R L ∧
    Q*(R*(t*W+1)*L+R+R*t) ≤ Q*cost t W F₀ R L := by
  have := u.fixed
  have := u.allowance
  have := log_positive.trans u.logarithm
  have := zero_le_one.trans u.high
  unfold cost
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),
    mul_le_mul_of_nonneg_left ?_ (by positivity),mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_left (by positivity)

lemma Bounds.interpolation (u : Bounds D t W Q F₀ R L) :
    rowBits (t*D) W R ≤ Q*cost t W F₀ R L := by
  apply le_trans _ u.pays.2.2
  have main := scaled_degree (t:=t) u.degree
  have big : ((t*D*W:ℕ):ℝ)+1 ≤ Q*((t:ℝ)*W+1) := by
    rw [Nat.cast_mul]
    linarith only [u.high,mul_le_mul_of_nonneg_right main (Nat.cast_nonneg (α:=ℝ) W)]
  have r := u.fixed
  have step := mul_le_mul (mul_le_mul_of_nonneg_left big r) u.logarithm
    log_positive (by have := zero_le_one.trans u.high;positivity)
  unfold rowBits sampleBits
  linarith only [step,mul_le_mul_of_nonneg_left u.high r,mul_le_mul_of_nonneg_left main r]

lemma Bounds.values (u : Bounds D t W Q F₀ R L) (size : Height.size f ≤ Q*F₀)
    (format : bits I ≤ Q) (letters : volume m ≤ R) :
    bits I + Height.size f + D*(R+volume m) ≤ Q*cost t W F₀ R L := by
  apply le_trans _ u.pays.2.1
  have p := u.fixed
  linarith only [size,format,mul_le_mul u.degree
    (add_le_add (le_refl R) letters) (add_nonneg p (volume_nonneg _)) (zero_le_one.trans u.high)]

lemma Bounds.lifts (u : Bounds D t W Q F₀ R L) (size : Height.size f ≤ Q*F₀)
    (steps : fee C ≤ R) {q : ℕ} (disc : threshold K ≤ Q) (precision : (q:ℝ) ≤ Q) :
    threshold K + q + Height.debt (coefficients C τ f t) ≤ Q*cost t W F₀ R L := by
  apply le_trans _ u.pays.1
  have e := (Height.debt_le _).trans (coefficient_size C τ f t)
  have a := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α:=ℝ) t)
  have b := mul_le_mul (mul_le_mul_of_nonneg_left u.degree (Nat.cast_nonneg (α:=ℝ) t))
    steps (fee_nonneg C) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans u.high))
  linarith only [e,a,b,disc,precision]

end AtgCheck.Transfer.Chart
