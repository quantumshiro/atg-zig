import AtgCheck.Universal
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

noncomputable def selectPrice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Price ℚ E := Classical.choose (hilbert_modular (E:=E))

theorem selected_distance (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (selectPrice E).d = dist := (Classical.choose_spec (hilbert_modular (E:=E))).1

theorem next_dimension (k : ℕ) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin (k+1))), p.d = dist ∧ IsModRates (fun x => p x) := by
  obtain ⟨p,h⟩ := euclidean_flat (k+1)
  exact ⟨p,h,all_modular p⟩

end AtgCheck
