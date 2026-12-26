import AtgCheck.S16PrimeSchedule

/-! Choosing the accuracy exponent C after fixing the tensor power.
The same bound on assigned parameter sizes works for every B. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t d h : ℕ → ℕ} {p H Q M : ℕ → ℝ}

variable {m : ℕ → ℕ} {B C D : ℕ}

def effort (J : Scale) (Q : ℕ → ℝ) (C : ℕ) (i : ℕ) := Q i*J.n i^C

theorem accuracy (cost : Poly J f) (large : Super J Q)
    (power : Poly J (fun i => (t i:ℝ))) :
    ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ᶠ i in atTop,
      2*(Q i*f i)+(t i:ℝ)+(Q i*f i+1)*t i-effort J Q C i ≤ -Q i := by
  have p := ((((Poly.const J 2).mul cost).add ((Poly.const J 2).mul power)).add
    (cost.mul power)).add (Poly.const J 1)
  obtain ⟨C₀,h⟩ := p
  refine ⟨C₀,fun C hc => ?_⟩
  filter_upwards [h,large.dominates (Poly.const J 1),J.large 1] with i hi hq hj
  have a := (le_abs_self _).trans (hi.trans (pow_le_pow_right₀ hj hc))
  have b := mul_le_mul_of_nonneg_left a (zero_le_one.trans hq)
  unfold effort
  linarith only [b,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (t i)) hq]

theorem accurate (large : Super J Q) (words : Envelope J none (fun i => (m i:ℝ)))
    (h : ∀ᶠ i in atTop, 2*(Q i*f i)+(t i:ℝ)+(Q i*f i+1)*t i-effort J Q C i ≤ -Q i) :
    Tiny J (fun i => Prime.error (t i) (m i) (Q i*f i) (2*(Q i*f i)) (effort J Q C i)) := by
  apply (words.low large).le
  filter_upwards [h] with i hi
  rw [Prime.error]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hi) (Nat.cast_nonneg _)⟩

theorem magnitude (cost : Poly J f) (params : Envelope J (some D) M)
    (growth : ∀ᶠ i in atTop, |Q i| ≤ amplifier J (some D) i) :
    Envelope J (some D) (fun i => Prime.magnitude (M i) (2*(Q i*f i))) := by
  apply params.add
  refine ⟨_,(Poly.const J 2).mul cost.abs,?_⟩
  filter_upwards [growth] with i hi
  rw [abs_of_pos (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ 2*|Q i*f i| := by gcongr;exact le_abs_self _
    _ = 2*|f i| * |Q i| := by rw [abs_mul];ring
    _ ≤ _ := by gcongr

theorem extra (power : Poly J (fun i => (t i:ℝ))) (polynomial : Poly J g)
    (lower : PositiveGap J g) (overhead : Poly J u)
    (count : ∀ᶠ i in atTop, Real.logb 2 (m i) ≤ u i) :
    (∀ᶠ i in atTop, Real.logb 2 (m i) ≤ t i*g i/100+u i) ∧
    Envelope J none (fun i => (m i:ℝ)) := by
  have a : ∀ᶠ i in atTop, Real.logb 2 (m i) ≤ t i*g i/100+u i := by
    filter_upwards [count,lower.positive] with i hi hg
    exact hi.trans (le_add_of_nonneg_left (by positivity))
  exact ⟨a,count_bound power polynomial overhead a⟩

end AtgCheck.Transfer.Growth
