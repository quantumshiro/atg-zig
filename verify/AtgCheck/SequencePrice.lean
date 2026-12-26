import AtgCheck.SharedPower

/-! Stability is a consequence of the grids and the exact decomposition. -/
noncomputable section
namespace AtgCheck.PerCopy
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {E K : Type} [RCLike K]
variable {b : Bundle E} {s : Finset E}
namespace Sequence
variable (x : Sequence b K)

def relative (n : ℕ) := fro (x.L n)/fro (b.Y K)^n
def value [Dist E] (n : ℕ) := P (tensorObj (copies b n).layout (x.Z n))

lemma positive (n : ℕ) : 0 < (x.Q n : ℝ) := by exact_mod_cast x.pos n
lemma rel_nonneg (n : ℕ) : 0 ≤ x.relative n :=
  div_nonneg (fro_nonneg _) (pow_nonneg (fro_nonneg _) _)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma at_power (hb : b.On s) (n : ℕ) :
    let r := errorRate (x.relative n) (x.B n) (x.Q n)
    r < 1 → x.Z n ≠ 0 ∧
      (1-r)*(n*b.charge W-x.value n) ≤
        r*(n*(Metric.diam (s : Set E)*bits b.Index))+W s*Real.logb 2 3 := by
  intro r hr
  have v := Barrier.stability s (copies b n) (on b hb n)
    (x.Z n) (x.L n) (x.G n) _ _ (x.pos n) (x.eq n) (x.grid n) (x.high n)
  rw [magnitude,weight,size] at v
  obtain ⟨z,u⟩ := v hr
  refine ⟨z,?_⟩
  have eq : 1-r = 1 - Real.logb 2 (1+3*x.relative n) - (x.B n:ℝ)/(x.B n + x.Q n : ℝ) :=
    (sub_add_eq_sub_sub _ _ _)
  rw [eq,mul_left_comm (n:ℝ),← mul_assoc r]
  exact u

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma eventually_low :
    ∀ᶠ n in atTop, errorRate (x.relative n) (x.B n) (x.Q n) < 1 := by
  have lim : Tendsto (fun n => 6*x.relative n + (x.B n:ℝ)/x.Q n) atTop (𝓝 0) := by
    simpa [relative] using (x.small.const_mul 6).add x.sparse
  filter_upwards [lim.eventually_lt_const zero_lt_one] with n hn
  exact (rate_le (x.rel_nonneg n) (Nat.cast_nonneg _) (x.positive n)).trans_lt hn

theorem prices (hb : b.On s) :
    (b.charge W : EReal) ≤ liminf (fun n : ℕ => ((x.value n / n : ℝ) : EReal)) atTop :=
  price (mul_nonneg Metric.diam_nonneg (bits_nonneg b.Index)) (W_nonneg s)
    x.rel_nonneg (fun n => Nat.cast_nonneg (x.B n)) x.positive x.small x.sparse
    (Eventually.of_forall fun n hn => (x.at_power hb n hn).2)

end Sequence

end AtgCheck.PerCopy
