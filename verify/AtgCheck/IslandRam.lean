import AtgCheck.IslandRamWeighted
import AtgCheck.IslandReduction

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! End-to-end finite §11 contraction by the direct RAM back end.
The packed large-word speed estimate uses separate hypotheses in
the packet construction. -/
open OAI.NumberTheory.HeckeWeil.Flats
open Tasks.Panel StageDescent

variable {I : Type} [Fintype I] {d r k z w b : ℕ} (p : I → Islands.Descriptor d r)

theorem complete : (Cells.direct p).signed = result (Islands.panel p) ∧
    ((Cells.direct p).support.card:ℤ) = number (Islands.panel p) :=
  (Cells.direct p).panel

theorem initial (a : Cells.Assignment p k) {x : ℚ}
    (u : Islands.Reduction z x (result (Islands.panel p)))
    (size : ∀ i, (Islands.panel p i).width ≤ w)
    (bound : Fintype.card (Islands.Setting p) ≤ 2^b) :
    Close z z x a.signed ∧ a.support.card ≤ 2^(w+b) := by
  obtain ⟨h,t⟩ := Islands.initial p u.near size bound
  rw [a.equivalent.1]
  rw [←a.equivalent.2,a.population] at t
  exact ⟨h,by exact_mod_cast t⟩

open OAI.NumberTheory.Transcendence Tensor
variable {X F : Type} [Finite X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {L : Layout F X} {g : Geometry} {q : StageDescent.Parameters} {n : ℕ}

def launch (x : X → ℚ) (t : X → I → Islands.Descriptor d r)
    (s : ∀ u, Islands.Reduction (2048*q.E) (x u) (result (Islands.panel (t u))))
    (a : ∀ u, Cells.Assignment (t u) k)
    (f : ℕ → X → ℝ) (first : ∀ u, f 0 u = (a u).signed)
    (next : ∀ i, i<n → Step L g q i (f i) (f (i+1))) :
    Run L g q n (fun u => (x u:ℝ)) (f n) :=
  Islands.launch x t s f (fun u => by rw [first,(a u).equivalent.1]) next
end AtgCheck.IslandRam
