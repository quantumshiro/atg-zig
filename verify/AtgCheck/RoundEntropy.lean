import AtgCheck.RoundPrecision

/-! The number of history bits is small compared with the final
reference load. No disjointness between the sets of output paths is
assumed. The bound counts multiplicity. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}
open Asymptotics

theorem exterior (sz : 64≤unit h) (hh : h≠0)
    (lower : power (9*h) ≤ S^10) (ext : n≤power (h/2)) :
    n*upper h 30 ≤ S := by
  have d : 1000*unit h ≤ h := (Nat.mul_div_le _ _).trans (Nat.log_lt_self 2 hh).le
  apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
  apply le_trans _ lower
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ext) _)
  rw [upper,product,scaled]
  apply mono
  omega

theorem history (sz : 64≤unit h) (hc : C≤power (unit h))
    (p : x≤power (unit h)) (records : y*bundle h ≤ C*x*S) :
    y*upper h 70 ≤ S := by
  have t : C*x*upper h 70 ≤ bundle h := by
    apply le_trans _ (approximations h).1
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc p))
    rw [upper,lower,product,product]
    apply mono
    linarith only [sz]
  apply Nat.le_of_mul_le_mul_right _ (show 0<bundle h from positive _)
  calc
    _ = y*bundle h*upper h 70 := by ring
    _ ≤ C*x*S*upper h 70 := Nat.mul_le_mul_right _ records
    _ = S*(C*x*upper h 70) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ t

theorem overhead (ext : x*upper h 30 ≤ S) (cut : y*upper h 30 ≤ S)
    (hist : z*upper h 70 ≤ S) :
    (x+(y+z))*upper h 10 ≤ S :=
  together 30 20 10 (by decide) (by decide) ext (together 30 70 20 (by decide) (by decide) cut hist)

lemma relative {X : ℝ} (b : N≤rounds h L) (size : (S:ℝ)≤X*power N)
    (bits : x*upper h 10 ≤ S) :
    (x:ℝ)*(power (unit h):ℝ) ≤ X := by
  have e : N+unit h≤10*(unit h+1) := by have := round_limit b; omega
  have t : x*power (unit h)*power N ≤ S := by
    rw [mul_assoc,product,add_comm (unit h)]
    exact (Nat.mul_le_mul_left _ (mono e)).trans bits
  apply le_of_mul_le_mul_right _ (show 0<(power N:ℝ) by exact_mod_cast positive _)
  apply le_trans _ size
  exact_mod_cast t

theorem negligible (bits S N : ℕ → ℕ) (X : ℕ → ℝ) (L : ℕ)
    (b : ∀ᶠ h in atTop, N h≤rounds h L ∧ (S h:ℝ)≤X h*power (N h) ∧
      bits h*upper h 10 ≤ S h) :
    (fun h => (bits h:ℝ)) =o[atTop] X := by
  have lim : Tendsto (fun h => (power (unit h):ℝ)) atTop atTop := by
    simpa [Function.comp_def,power] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).comp large
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [b,lim.eventually (eventually_ge_atTop (1/ε))] with h ok th
  have st := relative ok.1 ok.2.1 ok.2.2
  have t : 1≤(power (unit h):ℝ)*ε := (div_le_iff₀ he).mp th
  have g : 0≤X h := (show 0≤(bits h:ℝ)*power (unit h) by positivity).trans st
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg g]
  linarith only [mul_le_mul_of_nonneg_left st he.le,
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) (bits h))]

end AtgCheck.Halving.Scale
