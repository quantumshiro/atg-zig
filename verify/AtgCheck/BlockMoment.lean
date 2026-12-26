import AtgCheck.PairMix

/-! A pointwise version of the two second-moment arguments in §10.
No independence of the rows within a group is assumed. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

omit [Field H] [Fintype H] in
theorem quadratic (g : Finset H) (f : J → H → ℝ) {a b : ℝ}
    (diag : ∀ x, (𝔼 j, f j x*f j x) ≤ a)
    (rest : ∀ x y, x≠y → (𝔼 j, f j x*f j y) ≤ b) :
    (𝔼 j, (∑ x ∈ g, f j x)^2) ≤ (g.card:ℝ)*(a+(g.card-1:ℝ)*b) := by
  simp only [sq,sum_mul_sum,expect_sum_comm]
  have row (x) (hx : x ∈ g) :
      (∑ y ∈ g, 𝔼 j, f j x*f j y) ≤ a+((g.card:ℝ)-1)*b := by
    have bound (y) : (𝔼 j, f j x*f j y) ≤ (if x=y then a-b else 0)+b := by
      split
      · subst y
        simpa using diag x
      · simpa using rest x y ‹x≠y›
    refine (sum_le_sum (fun y (_ : y ∈ g) => bound y)).trans ?_
    rw [sum_add_distrib,sum_ite_eq,if_pos hx,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum row

variable (f : Rows H I) {M : J → H →+ Bits I} [Nonempty J] {δ : ℝ}

def block (f : Rows H I) (M : J → H →+ Bits I) (g : Finset H) (p : Pick H J) :=
  𝔼 i, (∑ x ∈ g, atLane f M p i x)^2

theorem block_bound (cf : Centered f) (sm : Smooth M δ) (hd : 0≤δ)
    (g : Finset H) (small : g.card*δ ≤ 1) :
    (𝔼 p, block f M g p) ≤ 2*g.card*rms2 f := by
  let val (q : Pick H J × Bits I) := atLane f M q.1 q.2
  have diag (x) : (𝔼 q, val q x*val q x) ≤ rms2 f := by
    rw [prod_avg]
    exact (diagonal f M x).le
  have rest (x y) (h : x≠y) : (𝔼 q, val q x*val q y) ≤ δ*rms2 f := by
    rw [prod_avg]
    exact pair f cf sm hd h
  have q := quadratic g val diag rest
  rw [prod_avg] at q
  refine q.trans ?_
  rw [mul_right_comm 2,mul_comm (2*rms2 f)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := mul_le_mul_of_nonneg_right small (energy_nonneg f)
  nlinarith [energy_nonneg f]

omit [Nonempty J] in
theorem variance (g : Finset H) (m : H → ℝ) (cm : (𝔼 i, m i)=0) :
    (𝔼 a, 𝔼 b, (∑ x ∈ g, m (send a b x))^2) ≤ g.card*(𝔼 i, (m i)^2) := by
  let val (q : Scale H × H) (x : H) := m (send q.1 q.2 x)
  have diag (x) : (𝔼 q, val q x*val q x) ≤ 𝔼 i, (m i)^2 := by
    rw [prod_avg]
    simp only [← sq]
    exact (marginal (fun i => m i^2) x).le
  have rest (x y) (h : x≠y) : (𝔼 q, val q x*val q y) ≤ 0 := by
    rw [prod_avg]
    exact distinct m cm h
  have q := quadratic g val diag rest
  rw [prod_avg,mul_zero,add_zero] at q
  exact q

end AtgCheck.Repack
