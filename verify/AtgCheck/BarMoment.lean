import AtgCheck.ReplicaTail

/-! Equation (10.7), the raw second moment and new width energy. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Dose
open scoped BigOperators Classical
variable {W L : Type} [Fintype W] [Fintype L] {R x D n K : ℝ} {y : W → L → ℝ}

lemma split_square {u v : ℝ} (h : 0≤u) : u^2 ≤ 2*v^2 + 2*excess u v^2 := by
  have l : u≤v+excess u v := by
    linarith [show u-v≤excess u v from le_max_left ..]
  nlinarith [pow_le_pow_left₀ h l 2,sq_nonneg (v-excess u v)]

lemma square_sum (hy : ∀ w l, 0 ≤ y w l) (v : ℝ) :
    (∑ w, ∑ l, (y w l)^2) ≤ (size W L:ℝ)*(2*v^2)+
      2*(∑ w, ∑ l, excess (y w l) v^2) := by
  have q := sum_le_sum (s:=univ) (fun w _ => sum_le_sum (s:=univ)
    (fun l _ => split_square (v:=v) (hy w l)))
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at q
  rw [size,Nat.cast_mul,mul_assoc]
  linarith only [q]

lemma moment (hy : ∀ w l, 0 ≤ y w l) (hk : 0≤K) (hr : D^2 ≤ R)
    (h : n ≤ (size W L:ℝ)*R)
    (q : (∑ w, ∑ l, excess (y w l) (2*(R*x))^2) ≤ 32*K*n*(D*x)^2) :
    (∑ w, ∑ l, (y w l)^2) ≤ (size W L:ℝ)*(8+64*K)*(R*x)^2 := by
  have hr' := (sq_nonneg D).trans hr
  have j : n*D^2 ≤ size W L*R^2 :=
    (mul_le_mul_of_nonneg_right h (sq_nonneg D)).trans
      ((mul_le_mul_of_nonneg_left hr (show 0≤(size W L:ℝ)*R by positivity)).trans_eq
        (by ring))
  have p := mul_le_mul_of_nonneg_right j (show 0≤K*x^2 by positivity)
  linarith only [p,q,square_sum hy (2*(R*x))]

variable {d : ℕ} {w : W → L → Fin d → ℝ}

def energy (w : W → L → Fin d → ℝ) :=
  Real.sqrt ((d:ℝ)*size W L*∑ v, ∑ l, ∑ i, (w v l i)^2)

lemma width_squares (hw : ∀ v l i, 0≤w v l i)
    (cap : ∀ v l, ∑ i, w v l i ≤ y v l) :
    (∑ v, ∑ l, ∑ i, (w v l i)^2) ≤ ∑ v, ∑ l, (y v l)^2 := by
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro l _
  exact (sum_sq_le_sq_sum_of_nonneg (fun i _ => hw v l i)).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => hw v l i) (cap v l) 2)

theorem width_energy (hw : ∀ v l i, 0≤w v l i)
    (cap : ∀ v l, ∑ i, w v l i ≤ y v l)
    (q : (∑ v, ∑ l, (y v l)^2) ≤ (size W L:ℝ)*(8+64*K)*(R*x)^2)
    (hx : 0≤x) (size_limit : (size W L:ℝ)*R ≤ 6*K*n)
    (hk : 0≤K) (hr : 0≤R) (hn : 0≤n) :
    energy w ≤ Real.sqrt (d*(8+64*K))*(6*K)*(n*x) := by
  have j := mul_le_mul_of_nonneg_left ((width_squares hw cap).trans q)
    (show 0≤(d:ℝ)*size W L by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,j.trans ?_⟩
  rw [mul_pow _ (n*x),mul_pow _ (6*K),Real.sq_sqrt (by positivity)]
  have p := pow_le_pow_left₀ (by positivity) size_limit 2
  linarith only [mul_le_mul_of_nonneg_right p
    (show 0≤(d:ℝ)*(8+64*K)*x^2 by positivity)]

end AtgCheck.Repack
