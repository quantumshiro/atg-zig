import AtgCheck.CubeSampling

/-! A sparse coordinate comparison from cube exclusion. This uses
a binary product with one spare coordinate and reversible shears.
The strict factor is uniform in the size of the binary alphabet. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

variable {k g : ℕ} {j : I}
abbrev Corners (k : ℕ) := Finset (Fin k)
def budgetPairs (k : ℕ) (m : ℕ) : ℝ := 2^(2*k) * (32*m)
def stepSize (k g m : ℕ) : ℝ := (4 * budgetPairs k m * m * 2^g)⁻¹

theorem step_bounds (k g : ℕ) {m : ℕ} (hp : 0<m) :
    0 < stepSize k g m ∧ stepSize k g m ≤ 1 := by
  have h : (1:ℝ)≤m := by exact_mod_cast hp
  unfold stepSize budgetPairs
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by
    have a := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*k)
    have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=g)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le a
       (by linarith))) h) b)⟩

variable (bit : ∀ a : G, a+a = 0)
include bit

lemma realize (ht : 0≤t) (h1 : t≤1) (e : Fin k ↪ I) (hj : j ∉ Set.range e) :
    ∃ q : Price ℚ (Corners k), ∀ a b,
      t*|hop q a b - (symmDiff a b).card * axis p| ≤
        budgetPairs k (Fintype.card I) * R p j t := by
  let f (ab : Corners k × Corners k) (y : Pair I G) :=
    t * |hop p (corner e y ab.1) (corner e y ab.2) - (symmDiff ab.1 ab.2).card * axis p|
  have estimate : (𝔼 y, ∑ ab, f ab y) ≤ budgetPairs k (Fintype.card I) * R p j t := by
    rw [expect_sum_comm]
    apply le_trans (sum_le_sum fun i _ => sample p bit ht h1 e hj i.1 i.2)
    have card : Fintype.card (Corners k × Corners k) = 2^(2*k) := by
      simp [Corners,Fintype.card_finset,two_mul,pow_add]
    rw [sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,budgetPairs,← mul_assoc]
    let _ : Nonempty I := ⟨j⟩
    have h : (0:ℝ) < Fintype.card I := by positivity
    have m : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by unfold margin;linarith) (by positivity)) (pos p bit j t)
  obtain ⟨y,_,hy⟩ := exists_le_of_expect_le univ_nonempty estimate
  refine ⟨p.pull (corner e y),fun a b => ?_⟩
  rw [hop,Price.d_pull]
  exact (single_le_sum (f:=fun ab => f ab y)
    (fun _ _ => mul_nonneg ht (abs_nonneg _)) (mem_univ (a,b))).trans hy

theorem strict (gap : Mesh.Gap k g) (e : Fin k ↪ I) (hj : j ∉ Set.range e) :
    let t := stepSize k g (Fintype.card I)
    V p univ ≤ (1-t^2)*W p + 2*toll p j := by
  intro t
  let _ : Nonempty I := ⟨j⟩
  have hm : 0 < Fintype.card I := Fintype.card_pos
  have hp : (0:ℝ)<Fintype.card I := by positivity
  obtain ⟨ht,h1⟩ := step_bounds k g hm
  by_cases w : 0 < W p
  · have ap : 0 < axis p := div_pos w hp
    obtain ⟨q,h⟩ := realize p bit ht.le h1 e hj
    have big : 4*t^2*W p ≤ R p j t := by
      by_contra! small
      apply gap (q.scale (Real.sqrt (axis p))⁻¹ (by positivity))
      intro a b
      rw [hop,Price.d_scale,mul_pow,inv_pow,Real.sq_sqrt ap.le]
      apply le_of_mul_le_mul_right _ ap
      rw [show ∀ x, |x| * axis p = |x*axis p| by
        intros;rw [abs_mul,abs_of_pos ap],sub_mul,mul_right_comm,inv_mul_cancel₀ ap.ne',one_mul]
      apply le_of_mul_le_mul_left _ ht
      apply (h a b).trans
      apply (mul_le_mul_of_nonneg_left small.le
        (show 0≤budgetPairs k (Fintype.card I) by unfold budgetPairs; positivity)).trans
      apply le_of_eq
      unfold t stepSize axis budgetPairs
      field_simp
    unfold R loss at big
    linarith
  have z : W p = 0 := (axes p).antisymm' (not_lt.mp w)
  rw [z,mul_zero,zero_add]
  linarith [remaining p bit univ,toll_pos p j]

end AtgCheck.Poincare
