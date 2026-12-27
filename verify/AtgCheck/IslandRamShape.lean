import AtgCheck.IslandRamLink

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! The clock, state alphabet and machine word sizes are public.
All slots and all local witnesses are summed over. -/
structure Shape (b steps : ℕ) where
  height : ℕ
  alphabet : Catalog Bus.Phase

namespace Shape
variable {b steps : ℕ} (s : Shape b steps)

abbrev Guess := Slots b steps × s.alphabet.Evidence s.height

structure Fits (u : Link b steps) : Prop where
  time : u.cycles ≤ 2^s.height
  room : ∀ r, s.alphabet.Fits (u.bus r).device s.height

namespace Fits
variable {s} {u : Link b steps} (h : s.Fits u)
def score (g : s.Guess) := (h.room g.1).score Bus.sign g.2

theorem checked (r : Slots b steps) :
    ∃! t, Tag.localCheck (h.room r).machine t := (h.room r).unique

theorem evaluate :
    ∑ g, h.score g = ∑ r, u.value r := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => ((h.room r).sum Bus.sign).trans (u.result _ h.time)

theorem absolute :
    ∑ g, |h.score g| = ∑ r, |u.value r| := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ =>
    ((h.room r).abs_sum Bus.sign).trans (congrArg abs (u.result _ h.time))

end Fits

variable {I : Type} [Fintype I] (f : I → Link b steps)
def depth := Nat.clog 2 (univ.sup fun i => (f i).cycles)
def devices (i : I × Slots b steps) := ((f i.1).bus i.2).device

def assemble : Shape b steps := ⟨depth f,Catalog.cover (devices f) (depth f)⟩

theorem compiled (i : I) : (assemble f).Fits (f i) := by
  constructor
  · exact (le_sup (f:=fun j => (f j).cycles) (mem_univ i)).trans
      (Nat.le_pow_clog (by decide) _)
  · exact fun r => Catalog.covers (devices f) _ (i,r)
end Shape
end AtgCheck.IslandRam
