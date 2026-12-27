import AtgCheck.IslandRamSigns
import AtgCheck.IslandStage

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Route the §11 menus in their balanced cell order. A supplied
assignment can share logical pins between alternatives, permute them,
or fix some pins at descriptor assembly time. -/
namespace Cells
variable {I : Type} {d r k : ℕ} (p : I → Islands.Descriptor d r)

abbrev menu (i : I) (j : Fin r) (a : Fin d) :=
  (p i).block (Islands.place (p i).cap (j,a))

def family (q : I × Fin r) : Collection d where
  Local a := (menu p q.1 q.2 a).Local
  graph a := (menu p q.1 q.2 a).plans

structure Assignment (k : ℕ) where
  ports : ∀ q, (family p q).Ports k
  pins : I × Fin r → Fin k → Bool
  agrees : ∀ q, Region.Agrees (g:=(family p q).all) (ports q) (pins q)

variable [Fintype I]

def direct : Assignment p (Batch.pins (family p)) where
  ports := (Batch.direct (family p)).ports
  pins q := (family p q).expanded _
  agrees q := (family p q).agrees _

namespace Assignment
variable {p} (a : Assignment p k)

def batch : Batch (I × Fin r) d k := ⟨family p,a.ports⟩
abbrev cpu := a.batch.enough.cpu
abbrev Guess := a.cpu.Guess
def score (q : I × Fin r) := a.batch.enough.score q (a.pins q)

theorem unit (q : I × Fin r) (g : a.Guess) :
    |a.score q g| ≤ 1 := (a.batch.enough.checked q (a.pins q)).score_unit g

theorem exact (i : I) (j : Fin r) :
    (∑ g, a.score (i,j) g) = (p i).cell j ∧
    (∑ g, |a.score (i,j) g|) = ∏ t : Fin d, (menu p i j t).count := by
  obtain ⟨s,u⟩ := a.batch.enough.exact (i,j) _ (a.agrees (i,j))
  exact ⟨s.trans (prod_congr rfl fun t _ => (menu p i j t).value.symm),
    u.trans (prod_congr rfl fun t _ => (menu p i j t).paths.symm)⟩

end Assignment
end Cells
end AtgCheck.IslandRam
