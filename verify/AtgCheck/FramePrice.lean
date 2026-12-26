import AtgCheck.Universal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Consequences of joint convexity, homogeneity and transport.
A homogeneous spectral price is a sublinear function of placements.
Its total downward sensitivity along orthogonal blocks has a dimension-free
bound. This is the estimate used in the frame proof of Corollary 5.9. -/

noncomputable section
namespace AtgCheck.Frame
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube
open scoped Classical
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Laws] {p : Price ℚ E}

lemma subadd (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (x : Obj ℚ S) (f g : S → E) :
    p.pull (f+g) x ≤ p.pull f x + p.pull g x := by
  have step := convex_flat p hp f g (t := 1/2) (by constructor <;> norm_num) x
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,
    show (fun i => (1/2:ℝ) • f i + (1/2:ℝ) • g i) =
        (fun i => (1/2:ℝ) • (f+g) i) from funext fun i => (smul_add _ _ _).symm,
    hh.place (by norm_num) (f+g) x] at step
  linarith only [step]

lemma translation (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (x : Obj ℚ S) (f : S → E) (a : E) :
    p.pull (fun i => f i + a) x = p.pull f x := by
  have le (g : S → E) (z : E) : p.pull (fun i => g i + z) x ≤ p.pull g x := by
    have h := subadd hp hh x g (fun _ => z)
    rw [show p.pull (fun _ : S => z) x = 0 from Laws.colocate .., add_zero] at h
    exact h
  exact le_antisymm (le f a) (by simpa only [add_neg_cancel_right] using le (fun i => f i + a) (-a))

lemma weighted (hp : p.d = dist) (hh : FlatGrid.Homog p) (x : Obj ℚ S)
    {I : Type} (s : Finset I) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → S → E) :
    p.pull (∑ i ∈ s, c i • f i) x ≤ ∑ i ∈ s, c i * p.pull (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (Laws.colocate p x (0:E)).le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (subadd hp hh x _ _).trans (add_le_add (hh.place (hc i) (f i) x).le ih)

omit [InnerProductSpace ℝ E] in
lemma placement_cont {X : Type} [TopologicalSpace X] (hp : p.d = dist)
    (x : Obj ℚ S) (f : X → S → E) (hf : ∀ i, Continuous fun u => f u i) :
    Continuous (fun u => p.pull (f u) x) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  let d (u v : X) := (∑ i ∈ s, dist (f u i) (f v i)) * Tensor.bits r.X
  have h (u v : X) : p.pull (f u) r.obj ≤ p.pull (f v) r.obj + d u v := by
    simpa only [hp, d, Price.pull_apply] using Laws.move p r s (by simp [s]) (f u) (f v)
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_dist_tendsto_zero.mpr ?_
  have cont : Continuous (fun v => d v u) :=
    (continuous_finsetSum _ fun i _ => (hf i).dist continuous_const).mul continuous_const
  have z : d u u = 0 := by simp [d]
  refine squeeze_zero (fun _ => dist_nonneg) (fun v => ?_) (z ▸ cont.tendsto u)
  rw [Real.dist_eq, abs_le]
  have e : d u v = d v u := by simp only [d, dist_comm]
  constructor <;> linarith only [h u v, h v u, e]

/-- Uniform transport constant for a single tensor, valid for every ambient
dimension and every flat with the prescribed wire lengths. -/
def Control (x : Obj ℚ S) (w : S → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : Price ℚ V), q.d = dist → ∀ (f g : S → V) (D : ℝ),
    (∀ i, dist (f i) (g i) ≤ D * w i) → q.pull f x ≤ q.pull g x + D * C

lemma control_exists (x : Obj ℚ S) (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C, Control x w C := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, w i) * Tensor.bits r.X,
    mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (Tensor.bits_nonneg _), ?_⟩
  intro V _ _ q hq f g D h
  have t := Laws.move q r s (by simp [s]) f g
  rw [hq] at t
  rw [← mul_assoc, Finset.mul_sum]
  exact t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun i _ => h i) (Tensor.bits_nonneg _)))

/-- A Lipschitz bound for simultaneous weighted moves controls the sum of
squares of the positive drops. The weights in the proof are the drops themselves. -/
lemma drops {I : Type} [Fintype I] (hp : p.d = dist) (hh : FlatGrid.Homog p)
    (x : Obj ℚ S) (f : S → E) (g : I → S → E) (w : S → ℝ) (C : ℝ)
    (ctrl : Control x w C)
    (moves : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∀ j,
      dist ((∑ i, c i) • f j) ((∑ i, c i • g i) j) ≤ √(∑ i, c i ^ 2) * w j) :
    ∑ i, (max (p.pull f x - p.pull (g i) x) 0)^2 ≤ C^2 := by
  let c (i : I) := max (p.pull f x - p.pull (g i) x) 0
  have hc (i) : 0 ≤ c i := le_max_right _ _
  let W := ∑ i, c i ^ 2
  have he : W = (∑ i, c i) * p.pull f x - ∑ i, c i * p.pull (g i) x := by
    unfold W
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    rcases le_total (p.pull f x) (p.pull (g i) x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h)]
      ring
  have m := ctrl.2 p hp (fun j => (∑ i, c i) • f j) (∑ i, c i • g i) (√W) (moves c hc)
  rw [hh.place (Finset.sum_nonneg fun i _ => hc i) f x] at m
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : W ≤ √W * C := by linarith only [he, m, weighted hp hh x Finset.univ c hc g]
  have z : √W ≤ C := by
    rcases (Real.sqrt_nonneg W).eq_or_lt with h | h
    · exact h ▸ ctrl.1
    · exact le_of_mul_le_mul_left (by rw [← sq, Real.sq_sqrt hW]; exact b) h
  exact (Real.sqrt_le_iff.mp z).2

end AtgCheck.Frame
