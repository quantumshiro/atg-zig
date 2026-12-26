import AtgCheck.BarConstants
import AtgCheck.CutCount

/-! The simultaneous conclusion of (10.7), in a form with cleared
denominators. An outgoing width is charged at its source. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Dose
open scoped BigOperators Classical
variable {W L : Type} [Fintype W] [Fintype L] {R x D n K : ℝ} {y : W → L → ℝ}
variable {k d : ℕ} {w : W → L → Fin d → ℝ} {z : ℝ}

structure Estimates (n R D x C z : ℝ) (y : W → L → ℝ) (w : W → L → Fin d → ℝ) : Prop where
  lower : n ≤ (size W L:ℝ)*R
  upper : (size W L:ℝ)*R ≤ C*n
  first : ∀ v, (size W L:ℝ)*(𝔼 l, y v l) ≤ C*(n*x)
  second : (size W L:ℝ)*(∑ v, ∑ l, (y v l)^2) ≤ (C*(n*x))^2
  peak : ∀ v l, y v l ≤ 2*R*z
  width : energy w ≤ C*(n*x)
  tail : (∑ v, ∑ l, excess (y v l) (C*R*x)^2) ≤ C*n*(D*x)^2

theorem estimates (hx : 0≤x) (hn : 0≤n) (hr : D^2≤R)
    (lo : n ≤ (size W L:ℝ)*R) (hi : (size W L:ℝ)*R ≤ 6*k*n)
    (hy : ∀ v l, 0≤y v l) (hf : ∀ v, (𝔼 l, y v l) ≤ 4*R*x)
    (hp : ∀ v l, y v l ≤ 2*R*z)
    (t : (∑ v, ∑ l, excess (y v l) (2*(R*x))^2) ≤ 32*k*n*(D*x)^2)
    (hw : ∀ v l i, 0 ≤ w v l i) (cap : ∀ v l, ∑ i, w v l i ≤ y v l) :
    Estimates n R D x (barConstant k d) z y w := by
  obtain ⟨_,_,u,b,c,f⟩ := uniform k d
  have rp := (sq_nonneg _).trans hr
  have q := moment hy (by positivity) hr lo t
  refine ⟨lo,hi.trans (mul_le_mul_of_nonneg_right u hn),?_,?_,hp,?_,tail_enlarge rp hx hn t⟩
  · intro v
    exact (mul_le_mul_of_nonneg_left (hf v) (by positivity)).trans
      (rescale hx (by norm_num) hi b hn)
  · have h := rescale hx (Real.sqrt_nonneg _) hi c hn
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow _ (_*x),mul_pow _ x,mul_pow _ R,Real.sq_sqrt (by positivity)] at h2
    linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (size W L)),h2]
  exact (width_energy hw cap q hx hi (by positivity) rp hn).trans
    (mul_le_mul_of_nonneg_right f (by positivity))

end AtgCheck.Repack
