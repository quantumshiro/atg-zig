import AtgCheck.IslandRamCatalog

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A single finite state alphabet and a single tagged sorting
width can be chosen for any finite family. Off-path evidence has
weight zero, including independently sorted stale reads. -/
open Feedback

namespace Catalog
variable {I S : Type} [Fintype I] (d : I → Device S) (z : ℕ)

def index (p : I × RAM.Clock z) := ((d p.1).ram z).states p.2

def address (p : I × Memory.Tick z) :=
  let r := (d p.1).ram z
  r.addr r.states p.2

def written (p : I × Memory.Tick z) :=
  let r := (d p.1).ram z
  r.written r.states r.reads p.2

def cover : Catalog S where
  states := univ.image (index d z)
  addresses := univ.sup (address d z)
  words := univ.sup (written d z)

theorem covers (i : I) : (cover d z).Fits (d i) z := by
  constructor
  · intro j
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  · exact fun j => le_sup (f:=address d z) (mem_univ (i,j))
  · exact fun j => le_sup (f:=written d z) (mem_univ (i,j))

abbrev Evidence (a : Catalog S) (height : ℕ) := Tag.Evidence a.Control a.Address a.Word height

namespace Fits
variable {a : Catalog S} {x : Device S} {z : ℕ} (h : a.Fits x z) (weight : S → ℤ)
def score (t : a.Evidence z) :=
  if Tag.localCheck h.machine t then weight (t.1 (Fin.last _)).val else 0

theorem unique : ∃! t, Tag.localCheck h.machine t := Tag.unique _

theorem sum :
    (∑ t, h.score weight t) = weight (x.run (2^z)).1 := by
  have e := (h.follows (Fin.last _)).1
  rw [Device.recorded] at e
  exact (Tag.signed h.machine (fun s => weight s.val)).trans (congrArg weight e)

theorem abs_sum :
    (∑ t, |h.score weight t|) = |weight (x.run (2^z)).1| := by
  refine Eq.trans ?_ (h.sum (fun s => |weight s|))
  exact sum_congr rfl fun t _ => by simp [score,apply_ite abs]
end Fits
end Catalog
end AtgCheck.IslandRam
