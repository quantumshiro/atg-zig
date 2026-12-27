import AtgCheck.TagRouteScan

/-! Two delayed calls per block suffice for stable local sorting and exact gap insertion. The reverse call moves all records to their packet offsets and fixes all holes. -/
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

namespace Device
variable {W : Type} [Zero W] [NeZero d] (p : 0 < b) (h : q ≤ m)
  (fit : (slots q b+d)*b ≤ m)

def target (f : Fin q → Fin d) : Fin q ↪ Fin m :=
  if e : Monotone f then (Runs.place f p e).trans (Reverse.old fit) else Reverse.old h

abbrev Evidence (q m d : ℕ) (W : Type) :=
  Stable.Proof m q (Fin d) W × ((Fin m → Fin m) × (Fin m → W))

def aligned (f : Fin q → Fin d) (x : Fin q → W) (u : Evidence q m d W) :=
  Stable.scan h f x u.1 ∧
  Reverse.accept h (target p h fit u.1.order.2) u.1.words u.2

def result (f : Fin q → Fin d) (x : Fin q → W) : Evidence q m d W :=
  let a := target p h fit (Stable.lane f)
  ⟨Stable.result h f x,Complete.address a (Reverse.old h),Complete.fill a (x ∘ Stable.perm f)⟩

theorem unique (f : Fin q → Fin d) (x : Fin q → W) (u : Evidence q m d W) :
    aligned p h fit f x u ↔ u = result p h fit f x := by
  rcases u with ⟨s,v⟩
  rw [aligned,Stable.forced,Reverse.check]
  constructor
  · rintro ⟨a,e⟩
    change s = _ at a
    subst s
    exact Prod.ext rfl e
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨rfl,rfl⟩

omit [NeZero d] in
theorem sends (f : Fin q → Fin d) (x : Fin q → W) (i : Fin q) :
    (result p h fit f x).2.2 (Reverse.old fit (Runs.move f p i)) = x i := by
  let a := target p h fit (Stable.lane f)
  have e : a ((Stable.perm f).symm i) = Reverse.old fit (Runs.move f p i) := by
    unfold a
    rw [target,dif_pos (Stable.sorted f)]
    rfl
  change Complete.fill a (x ∘ Stable.perm f) _ = _
  rw [← e,Complete.read,Function.comp_apply,Equiv.apply_symm_apply]

end Device
end Radix

end AtgCheck.TagRoute
