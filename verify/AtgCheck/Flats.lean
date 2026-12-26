import AtgCheck.Coherent
import OAI.NumberTheory.HeckeWeil.Flats.Proof
import OAI.NumberTheory.HeckeWeil.T.Exact.Laws

namespace AtgCheck
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube TensorRate

theorem euclidean_flat (d : ℕ) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin d)), p.d = dist :=
  OAI.NumberTheory.HeckeWeil.Flats.api.exists_price d

theorem hilbert_modular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ p : Price ℚ E, p.d = dist ∧ IsModRates (fun x => p x) ∧ FlatGrid.Homog p ∧
      ∀ (S : Type) (f g : S → E) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → ∀ x : Obj ℚ S,
        p.pull (fun i => (1 - t) • f i + t • g i) x ≤
          (1 - t) * p.pull f x + t * p.pull g x := by
  let := Laws.hwAssembled
  obtain ⟨p,h,hm,hh⟩ := homogeneous_flat (E:=E) euclidean_flat
  exact ⟨p,h,hm,hh,fun _ f g _ ht x => convex_flat p h f g ht x⟩

/-- A common reference for all inner product spaces, not a separate
unconstrained choice for each dimension. -/
theorem reference_exists : ∃ p : Price ℚ Frame.Space,
    p.d = dist ∧ FlatGrid.Homog p ∧ Frame.Symmetric p := by
  let := Laws.hwAssembled
  exact Frame.invariant euclidean_flat

noncomputable def referencePrice := Classical.choose reference_exists

theorem compatible_exists (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ p : Price ℚ E, Frame.Compatible referencePrice p := by
  let := Laws.hwAssembled
  obtain ⟨d,h,s⟩ := Classical.choose_spec reference_exists
  exact Frame.transfer referencePrice d h s

noncomputable def selectPrice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Price ℚ E := Classical.choose (compatible_exists E)

theorem selected_distance (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (selectPrice E).d = dist := (Classical.choose_spec (compatible_exists E)).dist_eq

theorem selected_homogeneous (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    FlatGrid.Homog (selectPrice E) := (Classical.choose_spec (compatible_exists E)).homog

theorem selected_modular (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsModRates (fun x => selectPrice E x) := all_modular _

theorem selected_convex {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : S → E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Obj ℚ S) :
    (selectPrice E).pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * (selectPrice E).pull f x + t * (selectPrice E).pull g x := by
  let := Laws.hwAssembled
  exact convex_flat _ (selected_distance E) f g ht x

/-- Corollary 5.9 for OpenAI's modular comparison. The same choices work for
all finite rational tensors and across different real Hilbert spaces. -/
theorem isometry_invariant {E F S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite S]
    (f : S → E) (g : S → F) (h : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    (selectPrice E).pull f = (selectPrice F).pull g := by
  let := Laws.hwAssembled
  obtain ⟨d,hh,s⟩ := Classical.choose_spec reference_exists
  exact Frame.cross d hh s (Classical.choose_spec (compatible_exists E))
    (Classical.choose_spec (compatible_exists F)) f g h

theorem isometric_embedding {E F S : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite S]
    (i : E → F) (hi : Isometry i) (f : S → E) :
    (selectPrice E).pull f = (selectPrice F).pull (i ∘ f) :=
  isometry_invariant _ _ (fun _ _ => (hi.dist_eq _ _).symm)

theorem next_dimension (k : ℕ) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin (k+1))), p.d = dist ∧ IsModRates (fun x => p x) := by
  obtain ⟨p,h⟩ := euclidean_flat (k+1)
  exact ⟨p,h,all_modular p⟩

end AtgCheck
