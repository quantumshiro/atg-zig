import AtgCheck.TagRouteUnique

/-! Canonical extension transports arbitrary words exactly, including zeros. The active input and output embeddings need not cover the entire call. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Complete
variable {m : ℕ} (src dst : I ↪ Fin m)

variable {W : Type} [Zero W]

def fill (f : I ↪ Fin m) (x : I → W) := Function.extend f x (fun _ => 0)

@[simp] lemma read (x : I → W) (f : I ↪ Fin m) (i : I) : fill f x (f i) = x i :=
  f.injective.extend_apply _ _ _

lemma zero (f : I ↪ Fin m) (x : I → W) {i : Fin m} (h : i ∈ idle f) :
    fill f x i = 0 := Function.extend_apply' _ _ _ h

theorem transports (x : I → W) :
    Tag.Valid (address src dst) (fill src x) (fill dst x) := by
  refine ⟨(address src dst).bijective,?_⟩
  intro i
  by_cases t : i ∈ used dst
  · obtain ⟨j,rfl⟩ := t
    rw [active,read,read]
  have a : address src dst i = increasing src dst ⟨i,t⟩ := inactive src dst ⟨i,t⟩
  rw [zero dst _ t,a,zero src _ (increasing src dst ⟨i,t⟩).property]

theorem routed (x y : I → W) (p : Fin m → Fin m) :
    Valid src dst p ∧ Tag.Valid p (fill src x) (fill dst y) ↔
    p = address src dst ∧ y = x := by
  constructor
  · rintro ⟨v,t⟩
    refine ⟨(canonical_iff src dst _).mp v,funext fun i => ?_⟩
    have h := t.2 (dst i)
    simpa [v.2.1] using h
  rintro ⟨rfl,rfl⟩
  exact ⟨valid ..,transports ..⟩

end Complete

end AtgCheck.TagRoute
