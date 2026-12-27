import AtgCheck.ZigRationalNearest

/-! The selected index is uniquely determined by the half-unit
bound and tie rule. Rescaling gives a closest point on the original
binary grid and the absolute error bound in that grid's units. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

lemma separated (q : ℚ) (x y : ℤ) :
    ((|x-y|:ℤ):ℚ) ≤ |q-(x:ℚ)| + |q-(y:ℚ)| := by
  rw [Int.cast_abs,Int.cast_sub,abs_sub_comm q (x:ℚ)]
  exact abs_sub_le _ _ _

lemma separation (q : ℚ) (h : x ≠ y) :
    1 ≤ |q-(x:ℚ)| + |q-(y:ℚ)| := by
  have e : 1 ≤ |x-y| := by
    rcases lt_or_gt_of_ne h with l | l
    · rw [abs_of_neg (by omega : x-y < 0)]; omega
    rw [abs_of_pos (by omega : 0 < x-y)]
    omega
  exact le_trans (by exact_mod_cast e) (separated q x y)

lemma NearestEven.unique (hx : NearestEven q x) (hy : NearestEven q y) : x = y := by
  by_contra h
  have h1 := separation q h
  have ax := Int.even_iff.mp (hx.2 (by linarith [hx.1,hy.1]))
  have ay := Int.even_iff.mp (hy.2 (by linarith [hx.1,hy.1]))
  have h2 : ((|x-y|:ℤ):ℚ) ≤ 1 := by linarith [hx.1,hy.1,separated q x y]
  have h3 : |x-y| ≤ 1 := by exact_mod_cast h2
  rw [abs_le] at h3
  omega

lemma NearestEven.optimal (h : NearestEven q x) (y : ℤ) :
    |q-(x:ℚ)| ≤ |q-(y:ℚ)| ∧ (x ≠ y → |q-(x:ℚ)| = |q-(y:ℚ)| → Even x) := by
  by_cases e : x = y
  · simp [e]
  have hs := separation q e
  exact ⟨by linarith [h.1],fun _ eq => h.2 (by linarith [h.1])⟩

def gridPoint (bits : ℕ) (z : ℤ) : ℚ := Dyad.value (z,-(bits:ℤ))

lemma rescale (q : ℚ) (z : ℤ) (bits : ℕ) :
    |q-gridPoint bits z| * 2^bits = |q * 2^bits - (z:ℚ)| := by
  have hp : 0 < (2:ℚ)^bits := by positivity
  have e : gridPoint bits z * 2^bits = z := by
    rw [gridPoint,Dyad.value,zpow_neg,zpow_natCast]
    simp [hp.ne']
  rw [← abs_of_pos hp,← abs_mul,sub_mul,e]
  rw [abs_of_pos hp]

def IsRounded (q : ℚ) (bits : ℕ) (z : ℤ) : Prop :=
  |q-gridPoint bits z| ≤ (1/2:ℚ) / 2^bits ∧
  (∀ y : ℤ, |q-gridPoint bits z| ≤ |q-gridPoint bits y|) ∧
  (∀ y : ℤ, y ≠ z → |q-gridPoint bits z| = |q-gridPoint bits y| → Even z)

theorem rounded_spec (q : ℚ) (bits : ℕ) : IsRounded q bits (roundedInt q bits) := by
  have h := rounded_even q bits
  have hp : 0 < (2:ℚ)^bits := by positivity
  unfold IsRounded
  rw [le_div_iff₀ hp,rescale]
  refine ⟨h.1,fun y => ?_,fun y hn he => ?_⟩
  · rw [← mul_le_mul_iff_left₀ hp,rescale,rescale]
    exact (h.optimal y).1
  apply (h.optimal y).2 hn.symm
  rw [← rescale,← rescale,he]

end Fraction
end AtgCheck.Zig.Scalar
