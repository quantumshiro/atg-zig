import AtgCheck.MassCover

/-! A structural error constant for (10.2), independent of widths,
precision and template scale. Units are bits throughout. -/
noncomputable section
namespace AtgCheck.Widths
open Finset
open scoped Classical
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

variable {a b c f m s u v y : ℝ} {p : I → ℝ}

def loss (b s c : ℝ) := 2*b*max (s^2) (c^2) / (b-s^2)

theorem absorb (h : s^2 < b) (m f y c : ℝ) :
    (s*(y+m)+c*f)^2 ≤ b*y^2 + loss b s c * (m^2+f^2) := by
  have pb := (sq_nonneg _).trans h.le
  have pos := sub_pos.mpr h
  let k := max (s^2) (c^2)
  have e : (s*m+c*f)^2 ≤ 2*k*(m^2+f^2) := by
    have a := mul_le_mul_of_nonneg_right (show s^2 ≤ k from le_max_left ..) (sq_nonneg m)
    have d := mul_le_mul_of_nonneg_right (show c^2 ≤ k from le_max_right ..) (sq_nonneg f)
    linear_combination 2*a + 2*d + sq_nonneg (s*m-c*f)
  unfold loss
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ pos]
  change _ ≤ 2*b*k*(m^2+f^2)
  linear_combination mul_le_mul_of_nonneg_left e pb + sq_nonneg ((b-s^2)*y-s*(s*m+c*f))

lemma common (hp : ∀ i, 0<p i) (c : ℝ) : E p (fun _ => c) = (one p*c)^2 := by
  have h := escale p (fun _ => 1) c
  simp only [mul_one] at h
  rw [h,mul_pow,one,Real.sq_sqrt (epos hp _),mul_comm]

theorem occurrence (hp : ∀ i, 0<p i) {x : T → I → ℝ}
    (hm : 0≤m) (hu : 0≤u) (hc : 0≤c) (ha : 0≤a) (hs : 0≤s)
    (hf : 0≤f) (corrected : f ≤ m*Fintype.card T)
    (copies : m*Fintype.card T ≤ y+m)
    (ball : ∀ t, E p (x t) ≤ (a*m)^2)
    (selector : a*m + one p*u ≤ s*m) (gap : s^2 < b) :
    let bits := (Fintype.card T:ℝ)*u+c*f
    let w := fun i => (∑ t, x t i) + bits
    f ≤ m+y ∧ E p w ≤ b*y^2 + loss b s (one p*c)*(m^2+f^2) := by
  intro bits w
  have pos : 0 ≤ one p := Real.sqrt_nonneg _
  have bit : 0≤bits := by unfold bits; positivity
  have h := esum hp (u:=fun _ : T => a*m) (fun _ => mul_nonneg ha hm) ball univ
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  have e : E p w ≤ (Fintype.card T*(a*m)+one p*bits)^2 :=
    etri hp (by positivity) (by positivity) h (common hp bits).le
  have d := mul_le_mul_of_nonneg_right selector (Nat.cast_nonneg (Fintype.card T) (α:=ℝ))
  have k := mul_le_mul_of_nonneg_left copies hs
  have eq : (Fintype.card T:ℝ)*(a*m)+one p*bits ≤ s*(y+m)+(one p*c)*f := by
    unfold bits
    linear_combination d + k
  exact ⟨corrected.trans (by rwa [add_comm]),e.trans ((pow_le_pow_left₀
    (by positivity) eq 2).trans (absorb gap m f y (one p*c)))⟩

end AtgCheck.Widths
