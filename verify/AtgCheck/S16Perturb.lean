import AtgCheck.S16Certificate

/-! Telescoping error bounds for the first step of Lemma 16.2. -/
noncomputable section
namespace AtgCheck.Transfer
open scoped Classical
variable {ι I : Type} {A δ : ℝ} {d e h : ℕ}

structure Perturb (A δ : ℝ) (d : ℕ) (x y : ℂ) : Prop where
  first : ‖x‖ ≤ A^d
  second : ‖y‖ ≤ A^d
  error : ‖x - y‖ ≤ d * δ * A^d

namespace Perturb
variable {x y u v : ℂ}

theorem id (A δ : ℝ) : Perturb A δ 0 1 1 := by constructor <;> simp

theorem atom (ha : 1 ≤ A) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (h : ‖x-y‖ ≤ δ) :
    Perturb A δ 1 x y := by
  refine ⟨by simpa,by simpa,?_⟩
  simp only [Nat.cast_one,one_mul,pow_one]
  exact h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h) ha)

theorem mul (a : Perturb A δ d x y) (b : Perturb A δ e u v) :
    Perturb A δ (d+e) (x*u) (y*v) := by
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul,pow_add]
    exact mul_le_mul a.first b.first (norm_nonneg _) ((norm_nonneg _).trans a.first)
  · rw [norm_mul,pow_add]
    exact mul_le_mul a.second b.second (norm_nonneg _) ((norm_nonneg _).trans a.second)
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Nat.cast_add,pow_add]
  refine (add_le_add
     (mul_le_mul a.error b.first (norm_nonneg _) ((norm_nonneg _).trans a.error))
     (mul_le_mul a.second b.error (norm_nonneg _) ((norm_nonneg _).trans a.second))).trans_eq ?_
  ring

theorem pow (p : Perturb A δ 1 x y) (k : ℕ) :
    Perturb A δ k (x^k) (y^k) := by
  induction k with
  | zero => simpa using id A δ
  | succ k h => simpa only [pow_succ] using h.mul p

theorem monomial {x y : ι → ℂ} (p : ∀ j, Perturb A δ 1 (x j) (y j))
    (m : ι →₀ ℕ) (s : Finset ι) :
    Perturb A δ (∑ j ∈ s, m j) (∏ j ∈ s, x j ^ m j) (∏ j ∈ s, y j ^ m j) := by
  induction s using Finset.induction_on with
  | empty => simpa using id A δ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((p a).pow _).mul ih

end Perturb

namespace Certificate
variable {P : (I → ℂ) → ℝ → Prop} {V : I → ℂ} {u M : ℝ}
    {c : Certificate P V u ι}

theorem Fits.rounding (p : c.Fits d h M)
    (ha : 1 ≤ A) (hm : M ≤ A) (hp : 0 ≤ δ) (x : ι → ℂ)
    (hx : ∀ j, ‖x j‖ ≤ A) (he : ∀ j, ‖c.z j-x j‖ ≤ δ) (i : I) :
    ‖V i - c.atPoint x i‖ ≤ h * d * δ * A^d := by
  have hA : 0 ≤ A := zero_le_one.trans ha
  have q (j) := Perturb.atom ha ((p.assignment j).trans hm) (hx j) (he j)
  rw [c.represents i,atPoint,MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have mass : ∑ m ∈ (c.φ i).support, (((c.φ i).coeff m).natAbs:ℝ) ≤ h := by
    exact_mod_cast p.mass i
  apply le_trans _ (show (∑ m ∈ (c.φ i).support, (((c.φ i).coeff m).natAbs:ℝ)) *
      (d*δ*A^d) ≤ h*d*δ*A^d from
    (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ d*δ*A^d)).trans_eq (by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hv => ?_
  rw [← mul_sub,norm_mul,Int.coe_castRingHom,Complex.norm_intCast]
  simp only [Nat.cast_natAbs,Int.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have deg : ∑ j ∈ m.support, m j ≤ d := (MvPolynomial.le_totalDegree hv).trans (p.degree i)
  apply (Perturb.monomial q m _).error.trans
  gcongr

end Certificate
end AtgCheck.Transfer
