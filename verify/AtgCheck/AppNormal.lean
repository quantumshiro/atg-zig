import AtgCheck.AppPolytope
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.ContinuousMap.Ordered

/-! Finite support functions on the sphere of the augmented space.
The separating-hyperplane argument uses the actual convex hull. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Eu (E : Type) [NormedAddCommGroup E] := WithLp 2 (Pos E)
abbrev Directions (E : Type) [NormedAddCommGroup E] := Metric.sphere (0 : Eu E) 1
abbrev Profile (E : Type) [NormedAddCommGroup E] := C(Directions E, ℝ)

def lin (q : Pos E) : Profile E :=
  ⟨fun u => ⟪(u : Eu E),WithLp.toLp 2 q⟫,by fun_prop⟩

def envelope (hs : s.Nonempty) : Profile E :=
  ⟨fun u => s.sup' hs (fun q => lin q u), by fun_prop⟩

lemma vertex_le (hs : s.Nonempty) {q : Pos E} (hq : q ∈ s) (u) :
    lin q u ≤ envelope hs u := le_sup' (fun q => lin q u) hq

lemma peak (hs : s.Nonempty) (u) : ∃ q ∈ s, envelope hs u = lin q u :=
  exists_mem_eq_sup' hs _

@[simp] lemma lin_zero : lin (0 : Pos E) = 0 := by ext; simp [lin]
@[simp] lemma lin_sum (x y : Pos E) (u) : lin (x+y) u = lin x u + lin y u := by
  simp [lin,inner_add_right]
@[simp] lemma lin_scale (c : ℝ) (x : Pos E) (u) : lin (c • x) u = c * lin x u := by
  simp [lin,inner_smul_right]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma single (x : Pos E) : ({x} : Finset (Pos E)).Nonempty := singleton_nonempty x

@[simp] lemma envelope_one (x : Pos E) : envelope (single x) = lin x := by
  ext; simp [envelope]

lemma envelope_pair (x y : Pos E) (u) :
    envelope (insert_nonempty x {y}) u = max (lin x u) (lin y u) := by
  simp [envelope]

lemma envelope_mink (hs : s.Nonempty) (ht : t.Nonempty) :
    envelope (mink_ne hs ht) = envelope hs + envelope ht := by
  ext u
  rw [ContinuousMap.add_apply]
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := peak (mink_ne hs ht) u
    obtain ⟨x,hx,y,hy,rfl⟩ := mink_mem.mp hq
    rw [e,lin_sum]
    exact add_le_add (vertex_le hs hx u) (vertex_le ht hy u)
  obtain ⟨x,hx,e⟩ := peak hs u
  obtain ⟨y,hy,f⟩ := peak ht u
  rw [e,f,← lin_sum]
  exact vertex_le _ (mink_mem.mpr ⟨x,hx,y,hy,rfl⟩) _

lemma envelope_dilate (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    envelope (dilate_ne c hs) = c • envelope hs := by
  ext u
  rw [ContinuousMap.smul_apply,smul_eq_mul]
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := peak (dilate_ne c hs) u
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    rw [e,lin_scale]
    exact mul_le_mul_of_nonneg_left (vertex_le hs hx u) hc
  obtain ⟨x,hx,e⟩ := peak hs u
  rw [e,← lin_scale]
  exact vertex_le _ (mem_image.mpr ⟨x,hx,rfl⟩) _

def normal (v : Eu E) (h : v ≠ 0) : Directions E :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul,h]⟩

lemma lin_normal (v : Eu E) (h : v ≠ 0) (x : Pos E) :
    ‖v‖ * lin x (normal v h) = ⟪v,WithLp.toLp 2 x⟫ := by
  change ‖v‖ * ⟪‖v‖⁻¹ • v,WithLp.toLp 2 x⟫ = _
  rw [real_inner_smul_left,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr h)]

variable [FiniteDimensional ℝ E]

theorem hull_of_support (hs : s.Nonempty) (ht : t.Nonempty) (h : envelope hs ≤ envelope ht)
    (x : Pos E) (hx : x ∈ s) : x ∈ convexHull ℝ (t : Set (Pos E)) := by
  by_contra bad
  obtain ⟨f,a,lo,hi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed bad
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ (Eu E)).surjective (f.comp L)
  have eq (y : Pos E) : ⟪v,WithLp.toLp 2 y⟫ = f y :=
    congrArg (fun g : Eu E →L[ℝ] ℝ => g (WithLp.toLp 2 y)) hv
  have lt (y) (hy : y ∈ t) : ⟪v,WithLp.toLp 2 y⟫ < ⟪v,WithLp.toLp 2 x⟫ := by
    rw [eq,eq]
    exact (lo y (subset_convexHull ℝ _ hy)).trans hi
  have nz : v ≠ 0 := by
    intro hv
    obtain ⟨y,hy⟩ := ht
    simpa [hv] using lt y hy
  obtain ⟨y,hy,e⟩ := peak ht (normal v nz)
  apply (lt y hy).not_ge
  rw [← lin_normal v nz,← lin_normal v nz,← e]
  exact mul_le_mul_of_nonneg_left ((vertex_le hs hx _).trans (h _)) (norm_nonneg _)

lemma support_mono (p : Price K E) (hp : Conic p) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : envelope hs ≤ envelope ht) : scalar p s ≤ scalar p t :=
  scalar_hull p hp hs (hull_of_support hs ht h)

lemma finite_majorant (f : Profile E) :
    ∃ (s : Finset (Pos E)) (h : s.Nonempty), f ≤ envelope h := by
  let U (x : Pos E) := {u : Directions E | f u < lin x u}
  have op (x) : IsOpen (U x) := isOpen_lt f.continuous (lin x).continuous
  have cover : Set.univ ⊆ ⋃ x, U x := by
    intro u _
    apply Set.mem_iUnion.mpr
    refine ⟨(f u + 1) • (u : Eu E).ofLp,?_⟩
    have g : ‖(u : Eu E)‖ = 1 := by simp
    change f u < lin _ u
    rw [lin_scale]
    change f u < (f u + 1) * ⟪(u : Eu E),(u : Eu E)⟫
    rw [real_inner_self_eq_norm_sq,g]
    linarith
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover U op cover
  refine ⟨insert 0 s,insert_nonempty ..,fun u => ?_⟩
  obtain ⟨x,hx,hf⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ u))
  exact (show f u < lin x u from hf).le.trans (vertex_le _ (mem_insert_of_mem hx) u)

end AtgCheck.Scored
