import AtgCheck.AppCode
import OAI.NumberTheory.Transcendence.TensorRate.BaseChange

/-! Appendix A for ordinary spectral systems on a whole Euclidean flat.
Use the OpenAI lift to a price over a sufficiently large field, including
when the original field is a number field. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)
open DiagonalPrice MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable [Fintype C] (r : Rates K E) (hr : r.d = dist)

include hr in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rates_lift :
    ∃ (F : Type) (_ : Field F) (q : Price F E),
      q.d = dist ∧ ∀ {D : Type} (P : Ket E D), r (P.obj K) = q (P.obj F) := by
  obtain ⟨F,_,σ,_,_,q,lift⟩ := r.big
  exact ⟨F,_,q,(funext fun a => funext fun b => lift.d a b).trans hr,
    fun P => (lift (P.obj K)).symm.trans (congrArg q (P.extended σ))⟩

include hr in
theorem segment_extrusion :
    r (((symbols f sep x).segment v).obj K) = r ((symbols f sep x).obj K) + ‖v‖ * bits C := by
  obtain ⟨_,_,q,h,e⟩ := rates_lift r hr
  rw [e,e,segment f sep x q h]

include hr in
theorem zonotope_extrusion [Fintype J] [Nonempty J] (u : J → E) (a b : X → E) (s : Finset X)
    (profile : ∀ g, support (univ.image u) (univ_nonempty.image _) g =
      ∑ i ∈ s, max ⟪g,a i⟫ ⟪g,b i⟫) :
    r (((symbols f sep x).copies u).obj K) =
      r ((symbols f sep x).obj K) + W (univ.image u) * bits C := by
  obtain ⟨_,_,q,h,e⟩ := rates_lift r hr
  rw [e,e,zonotope f sep x q h u a b s profile]

variable [Nonempty I] (z : ∀ i, A i)

include hr in
theorem projection_order_formula :
    r ((symbols f sep x).obj K) = expectation f x := by
  obtain ⟨_,_,q,h,e⟩ := rates_lift r hr
  rw [e,projection_order f sep x q h]

include hr in
theorem gaussian_cut_formula :
    r ((coset f z sep x).obj K) =
      Real.sqrt (2 * Real.pi) / 2 * ∫ g, (∫ t, rankLevel f x z K g t) ∂stdGaussian E := by
  obtain ⟨F,_,q,h,e⟩ := rates_lift r hr
  rw [e,gaussian_cut f sep x q h]
  simp_rw [rank_level]

include sep in
omit [∀ i, Fintype (A i)] [BorelSpace E] in
lemma dilation {t : ℝ} (ht : 0 ≤ t) :
    expectation f (fun i => t • x i) = t * expectation f x := by
  have eq (g : E) : ordered f (fun i => t • x i) g = t * ordered f x g := by
    let u := heights x g
    let y := fun i => t * u i
    have mono : Orders y (order u) :=
      ⟨(order_orders u).inj,fun i j h => mul_le_mul_of_nonneg_left ((order_orders u).mono i j h) ht⟩
    have e : heights (fun i => t • x i) g = y := by
      funext i
      exact real_inner_smul_right _ _ _
    rw [ordered,e,greedy_independent f sep mono,ordered,greedy,bill,bill,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm .. |>.symm
  rw [expectation,expectation,funext eq,integral_const_mul,mul_left_comm]

include hr in
theorem geometric_limit :
    Tendsto (fun t : ℝ => r ((symbols f sep (fun i => t • x i)).obj K) / t) atTop
      (𝓝 (cutValue f x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [projection_order_formula f sep _ r hr,dilation f sep x ht.le,
    mul_div_cancel_left₀ _ ht.ne',(gaussian_identity f x sep).2]

end AtgCheck.Abelian
