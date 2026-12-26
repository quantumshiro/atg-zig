import AtgCheck.Invariant
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Use one invariant reference space for all tensor placements. Only finite
configurations need to embed in the reference space, even if the given
space is nonseparable. -/
noncomputable section
namespace AtgCheck.Frame
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube TensorRate
open scoped Classical

abbrev Space := lp (fun _ : ℕ => ℝ) 2

variable {E F S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An orthonormal list of the required length in one fixed Hilbert space. -/
def intoSpace (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E →ₗᵢ[ℝ] Space := by
  let b := stdOrthonormalBasis ℝ E
  let z (i : Fin (Module.finrank ℝ E)) : Space := lp.single 2 i.val (1:ℝ)
  have oz : Orthonormal ℝ z := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show z i = lp.single 2 i.val (1:ℝ) from rfl, lp.inner_single_left]
    by_cases h : i = j
    · subst j
      simp [z]
    · have hj : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [z, lp.single_apply, hj, h]
  refine (b.toBasis.constr ℝ z).isometryOfOrthonormal (v := b.toBasis) b.orthonormal ?_
  simpa only [show b.toBasis.constr ℝ z ∘ b.toBasis = z from
    funext fun i => b.toBasis.constr_basis ℝ z i] using oz

def embed (s : Finset E) : E →ₗ[ℝ] Space := by
  let M := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  exact (intoSpace M).toLinearMap.comp M.orthogonalProjectionOnto.toLinearMap

lemma embed_short (s : Finset E) (a b : E) :
    dist (embed s a) (embed s b) ≤ dist a b := by
  let M := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact ((intoSpace M).norm_map (M.orthogonalProjectionOnto (a-b))).le.trans
    (M.norm_orthogonalProjectionOnto_apply_le _)

lemma embed_dist (s : Finset E) (a b : E) (ha : a ∈ s) (hb : b ∈ s) :
    dist (embed s a) (embed s b) = dist a b := by
  let M := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact ((intoSpace M).norm_map (M.orthogonalProjectionOnto (a-b))).trans
    (M.norm_orthogonalProjectionOnto_apply (M.sub_mem (Submodule.subset_span ha)
      (Submodule.subset_span hb)))

def onSet (q : Price ℚ Space) (s : Finset E) : Set (Price ℚ E) :=
  {p | p.pull (Subtype.val : s → E) = q.pull (fun i : s => embed s i.val)}

lemma on_closed (q : Price ℚ Space) (s : Finset E) : IsClosed (onSet q s) :=
  isClosed_eq (Price.continuous_pull _) continuous_const

structure Compatible (q : Price ℚ Space) (p : Price ℚ E) : Prop where
  dist_eq : p.d = dist
  homog : FlatGrid.Homog p
  agree : ∀ s : Finset E, p ∈ onSet q s

variable [Laws]

lemma transfer (q : Price ℚ Space) (hq : q.d = dist) (hh : FlatGrid.Homog q)
    (hs : Symmetric q) : ∃ p : Price ℚ E, Compatible q p := by
  have compact := (Laws.compact (K := ℚ) (dist : E → E → ℝ)).inter_right
    (show IsClosed {p : Price ℚ E | FlatGrid.Homog p} by
      simp only [FlatGrid.Homog, Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun x =>
        isClosed_eq (Price.continuous_eval _) (continuous_const.mul (Price.continuous_eval x)))
  suffices h : (∀ u : Finset (Finset E),
      (({p : Price ℚ E | ∀ a b, p.d a b ≤ dist a b} ∩ {p | FlatGrid.Homog p}) ∩
      ⋂ s ∈ u, onSet q s).Nonempty) by
    obtain ⟨p, ⟨_,ph⟩, hp⟩ := compact.inter_iInter_nonempty _ (on_closed q) h
    have eq (s : Finset E) : p ∈ onSet q s := Set.mem_iInter.mp hp s
    refine ⟨p, ?_, ph, eq⟩
    funext a b
    let s : Finset E := {a,b}
    have ha : a ∈ s := by simp [s]
    have hb : b ∈ s := by simp [s]
    have e : p.pull (Subtype.val : s → E) = q.pull (fun i : s => embed s i.val) := eq s
    have d := congrArg (fun r : Price ℚ s => r.d ⟨a,ha⟩ ⟨b,hb⟩) e
    simpa only [Price.d_pull, hq, embed_dist s a b ha hb] using d
  intro u
  let t := u.biUnion id
  refine ⟨q.pull (embed t), ⟨?_,?_⟩, Set.mem_iInter₂.mpr ?_⟩
  · intro a b
    rw [Price.d_pull, hq]
    exact embed_short t a b
  · intro c hc x
    rw [← Price.pull_comp, show (embed t) ∘ (c • ·) = fun i => c • embed t i from
      funext fun i => map_smul _ c i]
    exact hh.place hc (embed t) x
  intro s hs'
  have inc (i : s) : i.val ∈ t := Finset.mem_biUnion.mpr ⟨s,hs',i.property⟩
  change (q.pull (embed t)).pull (Subtype.val : s → E) = q.pull _
  rw [← Price.pull_comp]
  apply congruence hq hh hs
  intro i j
  exact (embed_dist _ _ _ (inc i) (inc j)).trans
    (embed_dist _ _ _ i.property j.property).symm

omit [Laws] in
lemma transport {q : Price ℚ Space} {p : Price ℚ E} (hp : Compatible q p)
    [Finite S] (f : S → E) :
    ∃ g : S → Space, (∀ i j, dist (g i) (g j) = dist (f i) (f j)) ∧ p.pull f = q.pull g := by
  let s := (Set.finite_range f).toFinset
  have mem (i) : f i ∈ s := by simp [s]
  let r : S → s := fun i => ⟨f i, mem i⟩
  refine ⟨embed s ∘ f, fun i j => embed_dist _ _ _ (mem i) (mem j), ?_⟩
  have h : p.pull (Subtype.val : s → E) = q.pull (fun i : s => embed s i.val) := hp.agree s
  change p.pull (Subtype.val ∘ r) = q.pull ((fun i : s => embed s i.val) ∘ r)
  rw [Price.pull_comp, Price.pull_comp, h]

theorem cross {q : Price ℚ Space} {p : Price ℚ E} {r : Price ℚ F}
    (hq : q.d = dist) (hh : FlatGrid.Homog q) (hs : Symmetric q)
    (hp : Compatible q p) (hr : Compatible q r) [Finite S]
    (f : S → E) (g : S → F) (h : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    p.pull f = r.pull g := by
  obtain ⟨f',hf,ef⟩ := transport hp f
  obtain ⟨g',hg,eg⟩ := transport hr g
  rw [ef, eg]
  exact congruence hq hh hs f' g' fun i j => by rw [hf, hg, h]

end AtgCheck.Frame
