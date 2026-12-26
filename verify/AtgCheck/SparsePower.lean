import AtgCheck.Coordinates

/-! Taking a product of copies, with two extra moves per coordinate. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] {k g : ℕ}

abbrev Key (I A : Type) (n : ℕ) := I × ((Fin n ⊕ Bool) × A)

def power (w : Walk G A) (j : I) (n : ℕ) (bit : ∀ a : G, a+a=0) :
    Walk (I → G) (Key I A n) where
  edge key := match key.2.1 with
    | .inl _ => lift w key.1 key.2.2
    | .inr true => exch key.1 j
    | .inr false => shear key.1 j
  rev := by
    rintro ⟨i,(_|(_|_)),a⟩
    · exact back w i a
    · exact reversible bit i j
    · exact involutive i j

def ordinary (w : Walk G A) := ∑ i, 𝔼 a, move p (lift w i a)

lemma power_cost (w : Walk G A) (j : I) (n : ℕ) (bit : ∀ a : G, a+a=0) :
    Fintype.card I * ((n:ℝ)+2) * cost (power w j n bit) p =
      n * ordinary p w + toll p j := by
  have card : (n:ℝ)+2 = Fintype.card (Fin n ⊕ Bool) := by simp
  rw [cost,pair,mul_assoc,mul_left_comm, Fintype.card_mul_expect, mul_sum,ordinary,mul_sum,toll,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pair,card,Fintype.card_mul_expect,Fintype.sum_sum_type,Fintype.sum_bool]
  simp [power,nsmul_eq_mul]

/-- The inherited coefficient can stay strictly below the arity. -/
theorem gain (bit : ∀ a : G, a+a=0) (gap : Mesh.Gap k g) (e : Fin k ↪ I)
    {j : I} (hj : j ∉ Set.range e)
    (n : ℕ) (size : 4 ≤ ((n:ℝ)+2)*stepSize k g (Fintype.card I)^2)
    {w : Walk G A} {c : ℝ} (hc : 0 ≤ c) (hb : Bound w c) :
    Bound (power w j n bit)
      (Fintype.card I*(1-stepSize k g (Fintype.card I)^2/2)*c +
        2*Fintype.card I*((n:ℝ)+2)) := by
  intro q
  let _ : Nonempty I := ⟨j⟩
  let t := stepSize k g (Fintype.card I)
  obtain ⟨ht,h1⟩ : 0<t ∧ t≤1 := step_bounds k g Fintype.card_pos
  have h0 : 0 ≤ 1-t^2 := by nlinarith
  have h2 : (1-t^2)*((n:ℝ)+2) ≤ (1-t^2/2)*n := by
    change 4 ≤ _*t^2 at size
    nlinarith
  have base : 0 ≤ ordinary q w := sum_nonneg fun i _ =>
    expect_nonneg fun a _ => move_pos _ _
  have id := power_cost q w j n bit
  have ineq : (n:ℝ)*ordinary q w ≤ Fintype.card I * ((n:ℝ)+2) * cost (power w j n bit) q := by
    rw [id]; exact le_add_of_nonneg_right (toll_pos _ _)
  have charge : toll q j ≤ Fintype.card I * ((n:ℝ)+2) * cost (power w j n bit) q := by
    rw [id]; exact le_add_of_nonneg_left (by positivity)
  have main : (1-t^2)*W q ≤ Fintype.card I*(1-t^2/2)*c*cost (power w j n bit) q := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<n+2 by positivity)
    calc
      _ ≤ (1-t^2)*(c*ordinary q w)*(n+2) := by
        gcongr; exact tensor q hb
      _ = ((1-t^2)*(n+2))*(c*ordinary q w) := by ring
      _ ≤ ((1-t^2/2)*n)*(c*ordinary q w) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1-t^2/2)*c*(n*ordinary q w) := by ring
      _ ≤ (1-t^2/2)*c*(Fintype.card I * ((n:ℝ)+2) * cost (power w j n bit) q) :=
        mul_le_mul_of_nonneg_left ineq (mul_nonneg (by linarith) hc)
      _ = _ := by ring
  rw [spread,← global,add_mul]
  exact (strict q bit gap e hj).trans (add_le_add main (by linarith))

end AtgCheck.Poincare
