import AtgCheck.TagRouteForward

/-! Trace each nonzero packed slot back through the gap-insertion call and the original block partition. In particular false records cannot arise in alignment padding. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Block
variable (f : Fin L → Fin d) (dummy : Fin d) (p : 0 < q) (t : 0 < b)

variable {W : Type} [Zero W] (h : q ≤ m) (fit : (slots q b+d)*b ≤ m)
  (x : Fin L → W)

lemma row_origin (u : Fin (slots L q)) (r : Fin ((slots q b+d)*b))
    (nz : wire f dummy p t h fit x u (Reverse.old fit r) ≠ 0) :
    ∃ j, Runs.move (line f dummy p u) t j = r ∧ data p x u j ≠ 0 := by
  let e := line f dummy p u
  let a := Device.target t h fit (Stable.lane e)
  have ne : Complete.fill a (data p x u ∘ Stable.perm e) (Reverse.old fit r) ≠ 0 := nz
  have z : Reverse.old fit r ∈ Complete.used a := by
    by_contra miss
    exact ne (Complete.zero _ _ miss)
  obtain ⟨i,hi⟩ := z
  rw [← hi,Complete.read] at ne
  refine ⟨Stable.perm e i,?_,ne⟩
  apply (Reverse.old fit).injective
  unfold a at hi
  rw [Device.target,dif_pos (Stable.sorted e)] at hi
  have eq : Runs.move e t (Stable.perm e i) = Runs.place (Stable.lane e) t (Stable.sorted e) i := by
    exact congrArg (Runs.place (Stable.lane e) t (Stable.sorted e))
      ((Stable.perm e).symm_apply_apply i)
  change Reverse.old fit (Runs.move e t (Stable.perm e i)) = _
  rw [eq]
  exact hi

lemma block_origin (j : Fin (packets L q d b)) (r : Fin b)
    (nz : read f dummy p t h fit x j r ≠ 0) :
    ∃ i : Fin L, assignment f dummy p t i = (j,r) := by
  let a := unflat (m:=slots L q) (q:=slots q b+d) j
  obtain ⟨v,hv,e⟩ := row_origin f dummy p t h fit x a.1 (flat a.2 r) nz
  have z : ∃ i : Fin L, split p L i = (a.1,v) := by
    by_contra miss
    exact e (Function.extend_apply' _ _ _ miss)
  obtain ⟨i,hi⟩ := z
  refine ⟨i,?_⟩
  change trip f dummy p t (split p L i) = _
  have q : align f dummy p t a.1 v = (a.2,r) := by
    rw [align,hv]
    exact finProdFinEquiv.symm_apply_apply _
  simp only [hi,trip,q]
  exact Prod.ext (linear _) rfl

end Block
end Radix

end AtgCheck.TagRoute
