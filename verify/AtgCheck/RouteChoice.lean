import AtgCheck.RouteFactors

/-! Bit and rank accounting for the choices of (17.7). We keep
the discrepancy at one label explicit, and never take logarithms of
cardinality zero. -/
noncomputable section
namespace AtgCheck.Route.Radix
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset Filter
variable {P d L k t J p q : ℕ} {D : Radix} {s y : ℝ}

def extra (D : Radix) : ℝ :=
  Real.logb 2 (↑(D.u*D.h) : ℝ) - Real.logb 2 D.order / 2

lemma detour_price : bits (Fin D.u × Fin D.h) = bits D.Label / 2 + D.extra := by
  rw [bits_eq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    bits_eq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,extra,order]
  ring

lemma Chosen.nn (h : Chosen P L D) : 0 ≤ D.extra := by
  have pos : (0:ℝ) < D.order := Nat.cast_pos.mpr D.positive
  have e := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ)) pos
    (Nat.cast_le.mpr h.lower)
  rw [Nat.cast_pow,Real.logb_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  unfold extra
  linarith

lemma Chosen.limit (h : Chosen P L D) (hp : 0 < P) (hl : 0 < L) :
    D.extra ≤ 2*Real.logb 2 P + 3/2*Real.logb 2 L := by
  have pos : (0:ℝ) < D.u * (D.h:ℝ) := by exact_mod_cast Nat.mul_pos D.hu D.hh
  have ok : (0:ℝ) < D.order := Nat.cast_pos.mpr D.positive
  have low : (0:ℝ) < ((↑((D.u*D.h)^2) : ℝ)) := by
    rw [Nat.cast_pow,Nat.cast_mul]
    positivity
  have e := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ)) low (Nat.cast_le.mpr h.upper)
  rw [Nat.cast_pow,Nat.cast_mul D.order,Nat.cast_mul (P^4),Nat.cast_pow,Nat.cast_pow,
    Real.logb_pow,Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  unfold extra
  linarith

lemma Chosen.log_error (h : Chosen (J^p) (J^q) D) (hJ : 0 < J) :
    D.extra ≤ (2*p+3/2*q) * Real.logb 2 J := by
  have b := h.limit (by positivity) (by positivity)
  rw [Nat.cast_pow,Nat.cast_pow,Real.logb_pow,Real.logb_pow] at b
  linarith

lemma Chosen.read (h : Chosen P L D) (a : D.Label) (l : ℤ) :
    Fintype.card (ReadBad a l) * L ≤ 40*(1+l.natAbs) * D.order := by
  rcases h.safe with ⟨small,_⟩|⟨large,_⟩
  · rw [read_small a l small,zero_mul];exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ D.hv
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ large).trans
    ((read_fraction a l).trans_eq (by ring))

lemma Chosen.reset (h : Chosen P L D) (a : D.Label) :
    Fintype.card (ResetBad a) * L ≤ D.order := by
  rcases h.safe with ⟨_,small⟩|⟨_,large⟩
  · rw [reset_small a small,zero_mul];exact Nat.zero_le _
  exact (Nat.mul_le_mul_left _ large).trans (reset_fraction a)

abbrev radices (a e : ℕ) := a + 5 + e*3005

/-- If s ≤ J^e and there are at most J^a coordinates then
q=a+5+3005e in Λ=J^q suffices for the entire union of repairs. -/
theorem power_bound {a e : ℕ} (hj : (3:ℝ) ≤ J) (hs : 1 ≤ s)
    (polynomial : s ≤ (J:ℝ)^e) (count : y ≤ (J:ℝ)^a) (ny : 0 ≤ y)
    {l : ℤ} (counter : (l.natAbs:ℝ) ≤ s^5+2) :
    (40*(1+(l.natAbs:ℝ))) * (y*s^3000) ≤ (↑(J^radices a e) : ℝ) := by
  have h1 : 1 ≤ s^5 := one_le_pow₀ hs
  have pos : 0 < s := by linarith
  have c : 40*(1+(l.natAbs:ℝ)) ≤ 160*s^5 := by linarith
  have bound : (160:ℝ) ≤ (J:ℝ)^5 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hj 5]
  calc
    _ ≤ 160*s^5*(y*s^3000) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = y*160*s^3005 := by ring
    _ ≤ ((J:ℝ)^a * J^5) * ((J:ℝ)^e)^3005 :=
      mul_le_mul (mul_le_mul count bound (by norm_num) (by positivity))
        (pow_le_pow_left₀ pos.le polynomial _) (by positivity) (by positivity)
    _ = _ := by rw [radices,Nat.cast_pow,pow_add,pow_add,pow_mul]

/-- Relative allowance per coordinate, with no division by the number
of coordinates. -/
lemma relative {n d : ℕ} {c : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hy : 0 ≤ y) (bad : (n:ℝ)*L ≤ c*d)
    (power : c*(y*s^3000) ≤ (L:ℝ)) :
    n*y ≤ (d:ℝ) * (s^3000)⁻¹ := by
  rw [le_mul_inv_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hL : (0:ℝ) < L)
  calc
    _ = (n:ℝ)*L*(y*s^3000) := by ring
    _ ≤ c*d*(y*s^3000) := mul_le_mul_of_nonneg_right bad (by positivity)
    _ = c*(y*s^3000)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right power (by positivity)

end AtgCheck.Route.Radix
