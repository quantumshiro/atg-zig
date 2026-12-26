import AtgCheck.MassGrid

/-! All distances use the same finite set of supply widths. The
certificate is the maximum for a fixed spectral point, rounded down.
The slack and the common denominator depend only on the masses. -/
noncomputable section
namespace AtgCheck.Widths
open Finset
open scoped Classical
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

variable {p : I → ℝ} {q : J → ℝ} {l a b : ℝ} {d : ℕ}

lemma slack (p : I → ℝ) (q : J → ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ d : ℕ, 0 < d ∧ ∃ r s : ℚ, 0 < r ∧ r < s ∧ (s:ℝ)^2 < b ∧
      (1+one p/d)*Real.sqrt a ≤ (r:ℝ)-one q/d := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt ha hab)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr'
  have pos := (Real.sqrt_nonneg a).trans_lt hr
  have diff := sub_pos.mpr hr
  have cost : 0 ≤ one p * Real.sqrt a + one q := by unfold one; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((one p*Real.sqrt a+one q)/(r-Real.sqrt a))
  have pn := (div_nonneg cost diff.le).trans_lt hn
  refine ⟨n,by exact_mod_cast pn,r,s,by exact_mod_cast pos,by exact_mod_cast hs,?_,?_⟩
  · have x := pow_lt_pow_left₀ hs' (pos.le.trans hs.le) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (ha.trans hab.le)] at x
  have key := (div_lt_iff₀ diff).mp hn
  field_simp
  linarith

theorem cover (hp : ∀ i, 0<p i) (hq : ∀ j, 0<q j) (ha : 0≤a)
    (hd : 0<d) (hl : 0≤l)
    (gap : (1+one p/d)*Real.sqrt a ≤ l-one q/d)
    {x : I → ℝ} (hx : ∀ i, 0≤x i) (ball : E p x ≤ 1)
    {y : I → ℝ} {z : J → ℝ} (hz : ∀ j, 0≤z j) (m : D p y ≤ a*D q z) :
    ∃ w ∈ net q d l, value (decode d (up d x)) y ≤ value (decode d w) z := by
  obtain ⟨w,hw,h⟩ := supply hq hd hl hz
  have nn : 0 ≤ 1 + one p / d := by unfold one; positivity
  refine ⟨w,hw,le_trans (dual hp nn (demand hp hd hx ball) y) (le_trans ?_ h)⟩
  have le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m) nn
  rw [Real.sqrt_mul ha,← mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_right gap (Real.sqrt_nonneg _))

/-- Pinning uses at most one extra block. The normalization is also
valid on zero demand, where no template is requested. -/
def normalized (p x : I → ℝ) (i : I) := (Real.sqrt (E p x))⁻¹ * x i

theorem normalize (hp : ∀ i, 0<p i) {x : I → ℝ} (hx : ∀ i, 0≤x i) :
    (∀ i, 0≤normalized p x i) ∧ E p (normalized p x) ≤ 1 ∧
      (∀ i, Real.sqrt (E p x) * normalized p x i = x i) := by
  have hn := epos hp x
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hx i),?_,?_⟩
  · unfold normalized
    rw [escale,inv_pow,Real.sq_sqrt hn]
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    rw [inv_mul_cancel₀ h.ne']
  intro i
  rcases hn.eq_or_lt with h|h
  · have le : (x i)^2 / p i ≤ E p x := single_le_sum (f:=fun j => (x j)^2 / p j)
      (fun j _ => div_nonneg (sq_nonneg _) (hp j).le) (mem_univ i)
    rw [← h,div_le_iff₀ (hp i)] at le
    rw [← h,Real.sqrt_zero,zero_mul]
    nlinarith
  unfold normalized
  rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',one_mul]

theorem pin (hp : ∀ i, 0<p i) {x : I → ℝ} (hx : ∀ i, 0≤x i)
    {m : ℕ} (hm : 0<m) (hd : 0<d) :
    let u := ⌈Real.sqrt (E p x) / m⌉₊
    (m:ℝ)*u ≤ Real.sqrt (E p x) + m ∧
    ∀ i, x i ≤ m*u*decode d (up d (normalized p x)) i := by
  intro u
  have pos : (0:ℝ)<m := by positivity
  have low : Real.sqrt (E p x) ≤ (m:ℝ)*u := by
    rw [mul_comm,← div_le_iff₀ pos]
    exact Nat.le_ceil _
  refine ⟨?_,?_⟩
  · have le := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0≤Real.sqrt (E p x) / m)).le pos.le
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at le
    rw [mul_comm]
    exact le
  obtain ⟨nonneg,_,eq⟩ := normalize hp hx
  intro i
  exact (eq i).ge.trans (mul_le_mul low (upper hd nonneg i).1 (nonneg _) (by positivity))

end AtgCheck.Widths
