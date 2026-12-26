import AtgCheck.RouteTree

/-! Explicit cost of the low-rank correction and the local binary sum
on each slab. Both arguments use the scale of Section 17.2. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
variable {L : Layout Plane X} {u v : X → ℂ} {w r : ℝ}

lemma positive_slab (hs : 3 ≤ s) : 0 < slab s := by
  have sp : 0 < s := by linarith
  unfold slab
  positivity

lemma slab_height (hs : 3 ≤ s) (hn : 1 ≤ n) :
    2 * height s n ≤ slab s := by
  have sp : 0 < s := by linarith
  have np : 0 < n := by linarith
  have hp : 0 ≤ height s n := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (by positivity) (positive_slab hs).le,mul_pow,height_sq sp np,slab,
    inv_pow,← pow_mul,mul_inv_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
  change s^22 * 2^2 ≤ _
  calc
    _ ≤ s^22*s^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num) (by linarith) _) (by positivity)
    _ = s^24 := by ring
    _ ≤ s^50 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hn

lemma slab_error (hs : 3 ≤ s) (hn : 1 ≤ n) :
    n*(height s n)^2 ≤ (slab s)^2 := by
  have sp : 0 < s := by linarith
  have np : 0 < n := by linarith
  rw [height_sq sp np,slab,inv_pow,← pow_mul,mul_inv_le_iff₀ (by positivity),
    le_inv_mul_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) np.le

lemma log_s (hs : 3 ≤ s) : 1 ≤ Real.logb 2 s := by
  have e : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne']
  exact e.ge.trans (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith))

theorem rank_bits [Fintype I] [Nonempty I] {k : ℕ} (pos : 0 < k) (hs : 3 ≤ s)
    (rank : (k : ℝ) ≤ Fintype.card I * (s^2000)⁻¹) :
    bits (Fin k) ≤ bits I - 2000 * Real.logb 2 s := by
  have sp : 0 < s := by linarith
  rw [bits_eq,bits_eq,Fintype.card_fin]
  have le := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ)) (Nat.cast_pos.mpr pos) rank
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_inv,Real.logb_pow] at le
  norm_num at le
  linarith

def side (τ η : ℝ) := τ/3 + η^2*(2/τ)

lemma side_cost (pos : 0 < τ) (low : 0 ≤ b) (high : b ≤ 1) :
    dist (pt η x b) (pt η (x+τ/3) 0) ≤ side τ η := by
  have e := distance_upper (η:=η) (a:=x) (x:=x+τ/3) (y:=0) (b:=b) (c:=2/τ)
    (by linarith) (by
      rw [add_sub_cancel_left]
      have p : 2*(τ/3)*(2/τ) = 4/3 := by field_simp;ring
      rw [p]
      nlinarith)
  rw [add_sub_cancel_left] at e
  exact e

lemma second_side (pos : 0 < τ) (low : 0 ≤ b) (high : b ≤ 1) :
    dist (pt η (x+2*τ/3) 0) (pt η (x+τ) b) ≤ side τ η := by
  have e := side_cost (x:=x) (η:=η) pos low high
  convert e using 1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,sq,sq]
  ring

lemma correction (hs : 3 ≤ s) (hn : 1 ≤ n)
    (rank : r ≤ n - 2000 * Real.logb 2 s) :
    side (slab s) (height s n) * n + slab s / 3 * r +
      side (slab s) (height s n) * n ≤
    n*slab s - 600 * slab s * Real.logb 2 s := by
  have h := positive_slab hs
  have small : (height s n)^2*(2/slab s)*n ≤ 2*slab s := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ h]
    linarith only [slab_error hs hn]
  unfold side
  linarith only [small,mul_le_mul_of_nonneg_left rank h.le,
    mul_le_mul_of_nonneg_left (log_s hs) h.le,h]

lemma log_one_plus (h : 0 ≤ x) : Real.logb 2 (1+x) ≤ 2*x := by
  have half : (1:ℝ)/2 ≤ Real.log 2 := by
    have t := Real.log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at t
    linarith
  rw [Real.logb,div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left half h,Real.log_le_sub_one_of_pos
    (show 0 < 1+x by positivity)]

lemma soft_price (hs : 3 ≤ s) (w : ℝ) :
    (2*slab s) * Real.logb 2
      ((2:ℝ)^(w/(2*slab s)) + (2:ℝ)^((w-600*slab s*Real.logb 2 s)/(2*slab s))) ≤
      w + tax s := by
  have h := positive_slab hs
  have sp : 0 < s := by linarith
  have e : (2:ℝ)^((w-600*slab s*Real.logb 2 s)/(2*slab s)) =
      (2:ℝ)^(w/(2*slab s)) * (s^300)⁻¹ := by
    rw [show (w-600*slab s*Real.logb 2 s)/(2*slab s) =
      w/(2*slab s) - Real.logb 2 s * (↑(300:ℕ) : ℝ) by push_cast; field_simp;ring]
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      Real.rpow_logb (by norm_num) (by norm_num) sp,div_eq_mul_inv]
  rw [e,← mul_one_add,Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num),mul_add,mul_div_cancel₀ _ (by positivity)]
  unfold tax
  linarith only [mul_le_mul_of_nonneg_left (log_one_plus (x:=(s^300)⁻¹) (by positivity)) h.le]

/-- The sum is charged on the *free cut indices*, before the next
piece of circuit is contracted. The second summand may be zero. -/
theorem slab_sum [Finite X] [Fintype I] [Nonempty I]
    (hs : 3 ≤ s) (hn : 1 ≤ n) (f : I → Plane) (support : L.supp ⊆ Set.range f)
    (inside : ∀ i, f i ∈ interval x (height s n) ∪ interval (x+slab s) (height s n))
    (base : Bound L u w) (alloc : n * slab s ≤ w)
    (extra : Bound L v (n*slab s - 600 * slab s * Real.logb 2 s)) :
    Bound L (u+v) (w + tax s) := by
  let A (b : Bool) := if b then u else v
  let P (b : Bool) := if b then w else w - 600 * slab s * Real.logb 2 s
  have h := positive_slab hs
  have cost (b : Bool) : Bound L (A b) (P b) := by
    cases b
    · exact fun p hp nz => (extra p hp nz).trans (sub_le_sub alloc le_rfl)
    exact base
  have len (p : Rates ℂ Plane) (hp : p.d = dist) : p.width f ≤ 2*slab s := by
    have a := width f (show 0 ≤ height s n from Real.sqrt_nonneg _) (le_add_of_nonneg_right h.le) inside p hp
    linarith only [a,slab_height hs hn]
  have soft := Bound.log_sum L A f support (by positivity) len P cost
  rw [Fintype.sum_bool,Fintype.sum_bool] at soft
  exact fun p hp nz => (soft p hp nz).trans (soft_price hs w)

end AtgCheck.Route
