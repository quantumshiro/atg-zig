import AtgCheck.PortRoutes
import Mathlib.Analysis.Real.Sqrt

/-! Weighted norms used to construct a single finite list of supply
vectors before a spectral point is chosen. -/
noncomputable section
namespace AtgCheck.Widths
open Finset
open scoped Classical
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def E (p x : I → ℝ) : ℝ := ∑ i, (x i)^2 / p i
def D (p z : I → ℝ) : ℝ := ∑ i, p i * (z i)^2
def value (x z : I → ℝ) : ℝ := ∑ i, x i * z i

variable {p : I → ℝ}

lemma epos (hp : ∀ i, 0<p i) (x : I → ℝ) : 0 ≤ E p x :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).le

lemma dpos (hp : ∀ i, 0<p i) (z : I → ℝ) : 0 ≤ D p z :=
  sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

lemma cauchy (hp : ∀ i, 0<p i) (x z : I → ℝ) :
    (value x z)^2 ≤ E p x * D p z := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => x i / Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * z i)
  have eq (i : I) : x i / Real.sqrt (p i) * (Real.sqrt (p i) * z i) = x i * z i := by
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne']
  simpa only [eq,div_pow,mul_pow,Real.sq_sqrt (le_of_lt (hp _)),value,E,D] using h

lemma dual (hp : ∀ i, 0<p i) {x : I → ℝ} {l : ℝ} (hl : 0≤l)
    (h : E p x ≤ l^2) (z : I → ℝ) :
    value x z ≤ l * Real.sqrt (D p z) := by
  have s := (cauchy hp x z).trans (mul_le_mul_of_nonneg_right h (dpos hp z))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (dpos hp z)]
  exact s

lemma escale (p x : I → ℝ) (l : ℝ) : E p (fun i => l * x i) = l^2 * E p x := by
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma emono (hp : ∀ i, 0<p i) {x y : I → ℝ} (h : ∀ i, 0≤x i ∧ x i ≤ y i) :
    E p x ≤ E p y :=
  sum_le_sum fun i _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (h i).1 (h i).2 _) (hp i).le

lemma etri (hp : ∀ i, 0<p i) {x y : I → ℝ} {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : E p x ≤ u^2) (hy : E p y ≤ v^2) :
    E p (fun i => x i + y i) ≤ (u+v)^2 := by
  let z := fun i => y i / p i
  have hz : D p z = E p y := by
    apply sum_congr rfl
    intro i _
    dsimp [z]
    field_simp [(hp i).ne']
  have m := dual hp hu hx z
  rw [hz] at m
  have le := m.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hv,hy⟩) hu)
  have eq : E p (fun i => x i + y i) = E p x + E p y + 2*value x z := by
    unfold E value
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [z]
    ring
  rw [eq]
  linarith

omit [Fintype T] in
lemma esum (hp : ∀ i, 0<p i) {x : T → I → ℝ} {u : T → ℝ}
    (hu : ∀ t, 0≤u t) (hx : ∀ t, E p (x t) ≤ (u t)^2) (s : Finset T) :
    E p (fun i => ∑ t ∈ s, x t i) ≤ (∑ t ∈ s, u t)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert t s ht ih =>
    simp only [sum_insert ht]
    exact etri hp (hu t) (sum_nonneg fun j _ => hu j) (hx t) ih

theorem optimizer (hp : ∀ i, 0<p i) {z : I → ℝ} (hz : ∀ i, 0 ≤ z i)
    {l : ℝ} (hl : 0≤l) :
    ∃ x : I → ℝ, (∀ i, 0≤x i) ∧ E p x ≤ l^2 ∧ value x z = l * Real.sqrt (D p z) := by
  let t := Real.sqrt (D p z)
  by_cases h : t = 0
  · refine ⟨fun _ => 0,fun _ => le_rfl,by simpa [E] using sq_nonneg l,?_⟩
    change value _ z = l*t
    simp [value,h]
  have sq : t^2 = D p z := Real.sq_sqrt (dpos hp z)
  refine ⟨fun i => (l/t)*(p i*z i),fun i => mul_nonneg (div_nonneg hl (Real.sqrt_nonneg _))
    (mul_nonneg (hp i).le (hz i)),?_,?_⟩
  · rw [escale]
    have e : E p (fun i => p i*z i) = D p z := by
      apply sum_congr rfl
      intro i _
      field_simp [(hp i).ne']
    rw [e,← sq,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ h)]
  have e : value (fun i => l/t*(p i*z i)) z = (l/t)*D p z := by
    unfold value D
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [e]
  change l/t*D p z = l*t
  rw [← sq]
  field_simp

end AtgCheck.Widths
