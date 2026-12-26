import AtgCheck.GateBundle
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Cost
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Divisibility

/-! Select one endpoint configuration per branch. Bound amplification
and the price of the integral operator by independent estimates. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

open Interpolation

variable {X Y J Ω K E : Type} [Fintype J] [Fintype Ω] [Fintype X]

lemma expand [Field K] (f : J → Y → X → ℤ) (sel : J → Ω) (x : Ω → X → K) :
    mix (stack f sel) x = ∑ j, act (f j) (x (sel j)) := by
  funext y
  simp only [mix,stack,finsum_eq_sum_of_fintype,Finset.sum_apply,act,
    Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp

lemma transfer_identity [Field K] {r : Bundle E} {f : J → X × r.Index → X → ℤ}
    (unity : ∀ y x, ∑ j, f j y x = if x = y.1 then r.Y ℤ y.2 else 0)
    (sel : J → Ω) (x : X → K) :
    mix (stack f sel) (fun _ => x) = tmul x (r.Y K) := by
  rw [expand]
  funext y
  simp only [Finset.sum_apply,act]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← Int.cast_sum,unity]
  simp [tmul,Bundle.Y_apply,mul_comm]

lemma stack_mass {f : J → Y → X → ℤ} (sel : J → Ω) (y : Y)
    {w : ℝ} (hw : ∀ j x, ‖f j y x‖ ≤ 2^w) :
    mass (stack f sel y) ≤ 2 ^ (bits J + bits X + w) := by
  have le : mass (stack f sel y) ≤ ∑ j, ∑ x, ‖f j y x‖ := by
    simp only [mass,stack,finsum_eq_sum_of_fintype]
    refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => by rw [Finset.sum_comm]; simp [apply_ite norm]
  refine le.trans ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ => hw j x).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (card_le_rpow_bits J) (card_le_rpow_bits X)
    (by positivity) (by positivity)) (by positivity)

lemma minimize {μ : Ω → ℝ} (hm : ∀ e, 0 ≤ μ e) (one : ∑ e, μ e = 1)
    (v : Ω → ℝ) : ∃ e, v e ≤ ∑ d, μ d * v d := by
  have : Nonempty Ω := by by_contra!; simp at one
  obtain ⟨e,_,best⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  refine ⟨e,?_⟩
  calc
    _ = ∑ d, μ d * v e := by rw [← Finset.sum_mul,one,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (best d hd) (hm d)

variable [Field K] [Finite Y]

lemma act_bound {p : Price K E} {L : Layout E X} {M : Layout E Y}
    {x : X → K} {t : Y → X → ℤ} {u v : ℝ}
    (ht : Fits p (tensorObj (M.prod L) (fun i => (t i.1 i.2 : K))) u)
    (hx : Fits p (tensorObj L x) v) :
    Fits p (tensorObj M (act t x)) (u+v) := by
  apply (ht.mul hx).res
  rw [← tensorObj_prod]
  exact res_sum (N := L) (f := fun w => (w,w.2)) (fun _ _ _ h => ⟨h,h.2⟩) fun _ => rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem operate {s : Finset E} {L : Ω → Layout E X} {M : Layout E Y}
    {f : J → Y → X → ℤ} {v μ : Ω → ℝ}
    (hm : ∀ e, 0 ≤ μ e) (one : ∑ e, μ e = 1)
    (support : M.supp ⊆ s) {budget : ℝ}
    (prices : ∀ j, ∃ B : Ω → ℝ,
      (∑ e, μ e * B e) + W s * bits J ≤ budget ∧
      ∀ (p : Price K E), Test s p → ∀ e,
        Fits p (tensorObj (M.prod (L e)) (fun i => (f j i.1 i.2 : K))) (B e)) :
    ∃ sel : J → Ω, ∀ (p : Price K E), Test s p → ∀ (x : Ω → X → K) (u : ℝ),
      (∀ e, Fits p (tensorObj (L e) (x e)) (v e + u)) →
      Fits p (tensorObj M (mix (stack f sel) x)) ((∑ e, μ e * v e) + u + budget) := by
  choose B avg fit using prices
  choose sel best using fun j => minimize hm one (fun e => v e + B j e)
  refine ⟨sel,fun p hp x u hx => ?_⟩
  rw [expand]
  let cost := (∑ e, μ e * v e) + u + budget - W s * bits J
  have row (j : J) : Fits p (tensorObj M (act (f j) (x (sel j)))) cost := by
    have h := best j
    simp only [mul_add,Finset.sum_add_distrib] at h
    refine (act_bound (fit j p hp _) (hx (sel j))).mono ?_
    unfold cost
    linarith only [avg j,h]
  refine (Fits.sum row support).mono ?_
  unfold cost
  linarith [mul_le_mul_of_nonneg_right (hp.fee (by rfl : s ⊆ s)) (bits_nonneg J)]

end AtgCheck.Motion
