import AtgCheck.FeedbackSelector

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The first comparison holds uniformly in the controller. Width is
charged once, after the original terminal layout has been restored. -/

open AtgCheck.Rail
variable {X : Type} {p : StageDescent.Price X} {r width : ℝ}

theorem price {I : Type} [Fintype I] {n : ℕ}
    (law : Laws p width) (j : I → ℤ) (v : I → X → ℝ)
    (cost : ∀ i, p (v i) r) (count : Fintype.card I ≤ 2^n) :
    p (weighted j v) (r + width*n) := by
  cases isEmpty_or_nonempty I with
  | inl h => simpa [weighted] using law.zero (r+width*n)
  | inr h =>
    have g (i : I) : p (fun x => v i x * (2:ℝ)^(j i)) r := by
      simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using law.scale ((2:ℝ)^(j i)) (cost i)
    apply law.mono (law.sum g)
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<Fintype.card I) (show (Fintype.card I:ℝ) ≤ 2^n by exact_mod_cast count)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 law.nonneg)

def Cheap (p : StageDescent.Price X) (s : Size) (B : ℕ) (d : ℝ) (z a : X → ℝ) :=
  ∃ C G L : X → ℝ, z-a = C+G+L ∧ p C ((2-d/2)*s.E) ∧
    (∀ x, Grid 2 (-((B+100*s.E:ℕ):ℤ)) (C x)) ∧
    (∀ x, Grid 2 (100*s.E:ℤ) (G x)) ∧ ∀ x, ‖L x‖ ≤ ((2:ℝ)^(100*s.E))⁻¹

namespace Controller
variable {F A : Type} [Finite X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {L : Layout F X} {s : Size} (c : Controller L A s)

/-- Equation (15.1). No distinctness of auxiliary pins is used. -/
theorem cheap {B : ℕ} {d : ℝ} {v u : A → X → ℝ}
    (law : Laws (Frame.cost L) width)
    (h : ∀ a, Saved (Frame.cost L) s.E B d (v a) (u a))
    (room : s.bits ≤ 800*s.E) (gap : width*s.bits ≤ d/2*s.E) :
    Cheap (Frame.cost L) s B d (c.Z v) (c.Z u) := by
  choose C G K e p hc hg hl using c.restore h
  have batch : Batch s.E B c.shiftAt (c.entry v) (c.entry u) C G K :=
    ⟨c.count.le.trans (Nat.pow_le_pow_right (by decide) room),fun i => c.shift i.1,
      fun i x => congrFun (e i) x,hc,hg,hl⟩
  have q := price law c.shiftAt C p c.count.le
  exact ⟨weighted c.shiftAt C,weighted c.shiftAt G,weighted c.shiftAt K,
    funext fun x => (batch.split x).1,law.mono q (by linarith only [gap]),
    fun x => (batch.split x).2.1,fun x => (batch.split x).2.2.1,
    fun x => (batch.split x).2.2.2⟩

end Controller
end AtgCheck.Feedback
