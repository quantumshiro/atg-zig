import AtgCheck.ProbeRays
import AtgCheck.ProbeFill

/-! The angular error due to ceiling the diagonal length vanishes under the two CAT comparisons. The limit recovers a common chart on all the columns. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

structure Experiment (C : Type) (k : ℕ) (H : ℝ) {I : Type} (U : Ultrafilter I) where
  length : I → ℝ
  slack : I → ℝ
  p : I → Price ℚ (C × Layer k)
  q : I → Price ℚ (Points C k)
  test (i : I) : Columns (p i) (length i) H (slack i)
  extension (i : I) : Samples (p i) (q i) (length i)
  long : Tendsto length U atTop
  fine : Tendsto slack U (𝓝 0)

namespace Experiment
variable {U : Ultrafilter I} (e : Experiment C k H U)

def ratio (j : C) (u : Axis k) (i : I) :=
  (e.p i).d (j,none) (j,some u) / e.length i

variable [Laws]
lemma ratio_limit (j : C) (u : Axis k) : Tendsto (e.ratio j u) U (𝓝 1) := by
  have z : Tendsto (fun i => e.slack i / e.length i) U (𝓝 0) :=
    e.fine.div_atTop e.long
  have lo : Tendsto (fun i => 1 - 2*(e.slack i / e.length i)) U (𝓝 1) := by
    simpa using (z.const_mul 2).const_sub 1
  have hi : Tendsto (fun i => 1 + e.slack i / e.length i) U (𝓝 1) := by
    simpa using z.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun i => ?_) (fun i => ?_)
  · have m := (e.test i).radius
    unfold ratio
    field_simp
    linarith [(e.test i).arm_lower j u]
  · have m := (e.test i).radius
    unfold ratio
    field_simp
    linarith [(e.test i).arm j u]

lemma cap {p : Price ℚ (C × Ray k)}
    (lim : ∀ x y, Tendsto (fun i => (rays (e.q i)).d x y) U (𝓝 (p.d x y)))
    (j : C) (x y : Ray k) : p.d (j,x) (j,y) ≤ dist x.loc y.loc := by
  have z : Tendsto (fun i => (1+2*e.slack i) / e.length i) U (𝓝 0) :=
    ((e.fine.const_mul 2).const_add 1).div_atTop e.long
  have v : Tendsto (fun i => dist (dir x.axis) (dir y.axis) + (1+2*e.slack i)/e.length i)
      U (𝓝 (dist (dir x.axis) (dir y.axis))) := by simpa using z.const_add (dist (dir x.axis) (dir y.axis))
  apply le_of_sq_le_sq _ dist_nonneg
  rw [Ray.loc,Ray.loc,← compare_rays]
  have dx := ((e.ratio_limit j x.axis).pow 2).const_mul (x.radius^2-x.radius*y.radius)
  have dy := ((e.ratio_limit j y.axis).pow 2).const_mul (y.radius^2-x.radius*y.radius)
  simp only [one_pow,mul_one] at dx dy
  apply le_of_tendsto_of_tendsto ((lim ..).pow 2)
    ((dx.add dy).add ((v.pow 2).const_mul (x.radius*y.radius)))
  filter_upwards [e.long.eventually_ge_atTop x.radius,e.long.eventually_ge_atTop y.radius] with i a b
  exact (e.extension i).triangle (e.test i) j x y a b

lemma limit [Nonempty C] [NeZero k] :
    ∃ p : Price ℚ (C × Ray k), Radial p H ∧
      ∀ x y, Tendsto (fun i => (rays (e.q i)).d x y) U (𝓝 (p.d x y)) := by
  have : Nonempty (Ray k) := ⟨origin k⟩
  have bdd (a b : C × Ray k) :
      ∃ d, ∀ᶠ i in (U : Filter I), (rays (e.q i)).d a b ≤ d := by
    refine ⟨a.2.radius + H + b.2.radius + 2,?_⟩
    filter_upwards [e.long.eventually_ge_atTop a.2.radius,e.long.eventually_ge_atTop b.2.radius,
      e.fine.eventually_le_const zero_lt_one] with i x y r
    exact ((e.extension i).bound (e.test i) a.1 b.1 a.2 b.2 x y).trans (by linarith)
  obtain ⟨p,lim⟩ := ultralimit U (fun i => rays (e.q i)) bdd
  refine ⟨p,⟨e.cap lim,?_,?_⟩,lim⟩
  · intro j i r hr
    let x : Ray k := ⟨(true,i),r,hr⟩
    let y : Ray k := ⟨(false,i),r,hr⟩
    have f := (lim (j,x) (j,y)).add (e.fine.const_mul 3)
    simp only [mul_zero,add_zero] at f
    apply ge_of_tendsto f
    filter_upwards [e.long.eventually_ge_atTop r] with i u
    exact (e.extension i).opposite (e.test i) j x u
  · intro j l x
    apply le_of_tendsto (lim ..)
    filter_upwards [e.long.eventually_ge_atTop x.radius] with i h
    exact (e.extension i).width (e.test i) j l x h

end Experiment

end AtgCheck.Probe
