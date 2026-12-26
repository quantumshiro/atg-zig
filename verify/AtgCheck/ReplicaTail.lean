import AtgCheck.ReplicaLoad
import AtgCheck.Incidences

/-! The positive-part estimate in (10.7). The bound follows from the
deviations before introducing any auxiliary tables. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V W : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Fintype W]
  {c : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I} {p : Pick H J}
  {N : Network V} {x D : ℝ} {R : ℕ}
variable {K : ℕ} {o : W → c.Root} {y : W → c.Lane I → ℝ}
  {m : ℝ} {f' : c.Root → c.Lane I → ℝ}
open Dose (excess)

lemma split_tail {u w a z : ℝ} (price : a ≤ z) (small : u≤2*w) :
    excess u (2*z)^2 ≤ 4*(w-a)^2 := by
  by_cases h : 0 ≤ u-2*z
  · rw [excess,max_eq_left h,show 4*(w-a)^2=(2*(w-a))^2 by ring]
    exact pow_le_pow_left₀ h (by linarith) 2
  rw [excess,max_eq_right (by linarith),zero_pow (by decide : 2≠0)]
  positivity

lemma tail_bound (a : Balanced N f M R x D c p) (b : Bounded o f M p y) (co : Owner c K o) :
    (∑ w, ∑ l, excess (y w l) (2*(R*x))^2) ≤ 16*K*squared f := by
  have u (w l) :
      excess (y w l) (2*(R*x))^2 ≤ 4*c.deltaSq f M p (o w) l :=
    split_tail (a.price (o w).1) (b w l)
  have e := co.total (fun z => ∑ l, c.deltaSq f M p z l)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  apply (sum_le_sum (fun w _ => sum_le_sum (fun l _ => u w l))).trans
  simp only [← mul_sum]
  linarith only [e,mul_le_mul_of_nonneg_left (mass_bound a) (Nat.cast_nonneg K)]

omit [Field H] in
lemma square_budget (s : ∑ v, rms2 (f v) ≤ Fintype.card V*(D*x)^2) :
    squared f ≤ nodes V H I*(D*x)^2 := by
  rw [normalize,mass,nodes]
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s
    (Nat.cast_nonneg (Fintype.card H))) (Nat.cast_nonneg (Fintype.card (Bits I)))).trans ?_
  exact le_of_eq (by ring)

theorem bar_tail (a : Balanced N f M R x D c p) (b : Bounded o f M p y)
    (co : Owner c K o) (s : ∑ v, rms2 (f v) ≤ Fintype.card V*(D*x)^2) :
    (∑ w, ∑ l, excess (y w l) (2*(R*x))^2) ≤ 16*K*nodes V H I*(D*x)^2 := by
  rw [mul_assoc (16*(K:ℝ))]
  exact (tail_bound a b co).trans (mul_le_mul_of_nonneg_left (square_budget s) (by positivity))

end AtgCheck.Repack
