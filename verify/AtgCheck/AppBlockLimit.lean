import AtgCheck.AppBlockPrice
import Mathlib.Analysis.Subadditive

/-! Lemma B.2. Cutting off a single block costs at most the logarithm
of its degree-table count times the width. Fekete's lemma and the
subsequence of multiples give the finite-length error. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] (u : Seed K I) (p : Price K E) (x : I → E)
  (t : I → ℝ) (hu : u ≠ 0)

def phi :=
  sSup ((fun n : ℕ => maximum u p x t n / n) '' Set.Ici 1)

include hu

lemma upper_mult (n j : ℕ) :
    maximum u p x t (j*n) ≤ (j : ℝ) * (maximum u p x t n + defect p x n) := by
  induction j with
  | zero =>
    have h := lower_step u p x t hu 0 0
    simp only [Nat.zero_add] at h
    simp only [Nat.cast_zero,zero_mul]
    linarith
  | succ j ih =>
    rw [Nat.succ_mul,add_comm,Nat.cast_add,Nat.cast_one]
    linarith only [upper_step u p x t hu n (j*n),ih]

lemma lower_bdd :
    BddBelow (Set.range fun n : ℕ => (-maximum u p x t n) / n) := by
  let z := maximum u p x t 1 + defect p x 1
  refine ⟨min 0 (-z),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases e : n = 0
  · simp [e]
  refine (min_le_right _ _).trans ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr ?_)
  have h := upper_mult u p x t hu 1 n
  rw [Nat.mul_one] at h
  unfold z
  linarith only [h]

lemma subadd : Subadditive (fun n => - maximum u p x t n) := by
  intro n m
  linarith only [lower_step u p x t hu n m]

lemma attained :
    IsLUB ((fun n : ℕ => maximum u p x t n / n) '' Set.Ici 1) (- (subadd u p x t hu).lim) := by
  let s := subadd u p x t hu
  have b := lower_bdd u p x t hu
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    have g := s.lim_le_div b (zero_lt_one.trans_le (Set.mem_Ici.mp hn)).ne'
    simpa [neg_div] using neg_le_neg g
  intro z hz
  have h : Tendsto (fun n : ℕ => maximum u p x t n / n) atTop (𝓝 (-s.lim)) := by
    simpa [neg_div] using (s.tendsto_lim b).neg
  apply le_of_tendsto h
  exact (eventually_ge_atTop 1).mono fun n hn => hz ⟨n,hn,rfl⟩

theorem converges : Tendsto (fun n : ℕ => maximum u p x t n / n) atTop
    (𝓝 (phi u p x t)) := by
  rw [phi,(attained u p x t hu).csSup_eq (by exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩)]
  simpa [neg_div] using ((subadd u p x t hu).tendsto_lim (lower_bdd u p x t hu)).neg

theorem finite_error (hn : 0 < n) :
    0 ≤ (n : ℝ) * phi u p x t - maximum u p x t n ∧
    (n : ℝ) * phi u p x t - maximum u p x t n ≤ defect p x n := by
  constructor
  · rw [sub_nonneg,mul_comm,← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    have h := attained u p x t hu
    rw [phi,h.csSup_eq (by exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩)]
    exact h.1 ⟨n,hn,rfl⟩
  rw [sub_le_iff_le_add',mul_comm]
  have step : Tendsto (fun j : ℕ => j*n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hn) tendsto_id
  apply le_of_tendsto (((converges u p x t hu).comp step).mul_const (n:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  simp only [Function.comp_apply,Nat.cast_mul]
  rw [← div_div,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < j),mul_comm _ (j:ℝ)]
  exact upper_mult u p x t hu n j

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem finite_length (hp : p.d = dist) (hn : 0 < n) :
    0 ≤ (n : ℝ) * phi u p x t - maximum u p x t n ∧
    (n : ℝ) * phi u p x t - maximum u p x t n ≤
      Fintype.card I * W (univ.image x) * Real.log (n+1) := by
  have h := finite_error u p x t hu hn
  rw [defect,Abelian.width p hp] at h
  exact h

end AtgCheck.Scored
