import AtgCheck.TagRouteControl
import AtgCheck.Mesh
import AtgCheck.ProbeAlgorithm

/-! Complete the partial switch tables on each group separately.
Only the occupied ports have prescribed images. -/
noncomputable section
namespace AtgCheck.Probe
open scoped Classical
namespace Positions
variable {X G : Type} {m : G → ℕ} (p : Positions X G m)

abbrev Fiber (p : Positions X G m) (g : G) := {x // (p.src x).1 = g}

def left (g : G) (x : p.Fiber g) : Fin (m g) :=
  Fin.cast (congrArg m x.property) (p.src x.val).2

def right (g : G) (x : p.Fiber g) : Fin (m g) :=
  Fin.cast (congrArg m ((p.same x.val).symm.trans x.property)) (p.dst x.val).2

theorem source (g : G) (i : p.Fiber g) : (⟨g,p.left g i⟩ : Slot m) = p.src i.val := by
  obtain ⟨i,rfl⟩ := i
  rfl

theorem target (g : G) (i : p.Fiber g) : (⟨g,p.right g i⟩ : Slot m) = p.dst i.val := by
  have cast (v : Slot m) (h : v.1 = g) :
      (⟨g,Fin.cast (congrArg m h) v.2⟩ : Slot m) = v := by
    subst g
    rfl
  exact cast _ ((p.same i.val).symm.trans i.property)

theorem complete (g : G) :
    ∃ f : Equiv.Perm (Fin (m g)), ∀ i, f (p.left g i) = p.right g i := by
  have : Finite (p.Fiber g) := Finite.of_injective (p.left g) (by
    intro i j e
    apply Subtype.ext
    apply p.src_inj
    rw [← p.source g i,← p.source g j,e])
  apply Equiv.Perm.exists_extending_pair
  · intro i j e
    apply Subtype.ext
    apply p.src_inj
    rw [← p.source g i,← p.source g j,e]
  · intro i j e
    apply Subtype.ext
    apply p.dst_inj
    rw [← p.target g i,← p.target g j,e]

def switches (g : G) := (p.complete g).choose

def wiring : Equiv.Perm (Slot m) := Equiv.sigmaCongrRight p.switches

theorem connected (i : X) : p.wiring (p.src i) = p.dst i := by
  let z : p.Fiber (p.src i).1 := ⟨i,rfl⟩
  have h := (p.complete (p.src i).1).choose_spec z
  exact (congrArg (fun v => (⟨(p.src i).1,v⟩ : Slot m)) h).trans (p.target _ z)

theorem spare (u : Slot m) :
    p.wiring u ∈ Set.range p.dst ↔ u ∈ Set.range p.src := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,p.wiring.injective ((p.connected i).trans e)⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,(p.connected i).symm⟩

end Positions
end AtgCheck.Probe
