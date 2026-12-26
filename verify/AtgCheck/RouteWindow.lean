import AtgCheck.RouteGap

/-! The normalized constants of Section 17. The polynomially small
quantities are expressed as inverses to give exact comparisons. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
variable {k M g w L o : ℝ} {m d : Load}

def height (s n : ℝ) := √((s^50*n)⁻¹)
def span (s : ℝ) := (s^3)⁻¹
def gain (s : ℝ) := (s^52)⁻¹
def slab (s : ℝ) := (s^11)⁻¹
def tax (s : ℝ) := 4 * slab s * (s^300)⁻¹

lemma height_sq (hs : 0 < s) (hn : 0 < n) : (height s n)^2 = (s^50*n)⁻¹ :=
  Real.sq_sqrt (by positivity)

lemma room (hs : 3 ≤ s) : (s^5 + 1) * (s^9)⁻¹ < span s := by
  have sp : 0 < s := by linarith
  have h : 1 ≤ s^5 := one_le_pow₀ (by linarith)
  have e : s^5+1 < s^6 := by
    rw [pow_succ]
    nlinarith
  rw [span,mul_inv_lt_iff₀ (by positivity),lt_inv_mul_iff₀ (by positivity)]
  convert mul_lt_mul_of_pos_left e (show 0 < s^3 by positivity) using 1
  ring

theorem window (hs : 3 ≤ s) (hk : 1 ≤ k*s)
    (hn : 1 ≤ m.total) (dSize : m.total/s ≤ m.D)
    (aux : m.aux ≤ m.total/s^2) :
    Window m s k (height s m.total) (span s) (gain s) := by
  have sp : 0 < s := by linarith
  have np : 0 < m.total := by linarith
  have one : 1 ≤ s := by linarith
  have bx : m.total ≤ s^2 * (k*m.D) := by
    rw [div_le_iff₀ sp] at dSize
    calc
      _ ≤ m.D*s := dSize
      _ ≤ k*s * (m.D*s) := le_mul_of_one_le_left (mul_nonneg m.nnD sp.le) hk
      _ = _ := by ring
  have h : m.total/s^2 ≤ k*m.D := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact bx
  refine ⟨hs,by unfold gain;positivity,?_,?_,aux.trans h,?_,?_⟩
  · unfold span
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hs 3]
  · rw [height_sq sp np,span,mul_inv_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ s^3*s^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [pow_le_pow_left₀ (by norm_num) hs 2]
      _ = s^5 := by ring
      _ ≤ s^50 := pow_le_pow_right₀ one (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn
  · unfold span
    rw [inv_mul_le_iff₀ (by positivity)]
    exact bx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by decide))
      (le_trans (by positivity) h))
  · rw [height_sq sp np,gain,le_inv_mul_iff₀ (by positivity),
      mul_inv_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left bx (show 0 ≤ s^50 by positivity) using 1
    ring

lemma endpoint (hs : 3 ≤ s) : (s^60)⁻¹ ≤ gain s := by
  have sp : 0 < s := by linarith
  rw [gain,inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma overhead (hs : 3 ≤ s) (count : n ≤ s^5+2) : n*tax s ≤ gain s := by
  have sp : 0 < s := by linarith
  have big : 1 ≤ s^5 := one_le_pow₀ (by linarith)
  have h : n*4 ≤ s^5*s^3 := by
    nlinarith only [count,big,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hs 3) (show 0 ≤ s^5 by positivity)]
  rw [tax,slab,gain,← mul_assoc,← mul_assoc,
    mul_inv_le_iff₀ (by positivity),mul_inv_le_iff₀ (by positivity),
    mul_assoc,le_inv_mul_iff₀ (by positivity)]
  calc
    _ ≤ s^52*(s^5*s^3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = s^60 := by ring
    _ ≤ s^311 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = _ := by ring

/-- Of all step counts permitted by (17.3), the slab cost remains
bounded by a single copy of the desired final gap. -/
lemma overhead_nat (hs : 3 ≤ s) (r : ℕ) (count : (r : ℝ) ≤ s^5) :
    ((r+2 : ℕ) : ℝ)*tax s ≤ gain s := by
  apply overhead hs
  push_cast
  linarith

end AtgCheck.Route
