import AtgCheck.IslandRamQuery

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A checked schedule of dictionary positions implements one
signed graph block. The list may visit tasks in any order. -/

abbrev Graph := Tasks.Panel.Block

structure Calls (g : Graph) where
  order : Fin (Fintype.card g.P) ≃ g.P
  fields : g.P → List Piece
  base : g.P → ℕ
  plus : g.P → ℕ

namespace Calls
variable {b slot : ℕ} {m : Mem} {s : State} {g : Graph} (c : Calls g)
def atPos (p : g.P) : Query :=
  ⟨c.fields p,⟨c.base p,g.ports.nodes p,g.keys⟩,c.plus p⟩

structure Formed (b slot : ℕ) (m : Mem) (w : g.Wire) : Prop where
  valid : ∀ p, (c.atPos p).Valid b slot m
  matchBits : ∀ p, Fields.digits m (c.fields p) = (g.ports.packet g.input w p).2.val

def row (b slot : ℕ) (p : g.P) := (c.atPos p).issue b slot

def issue (b slot : ℕ) := (List.ofFn c.order).flatMap (c.row b slot)

variable {c} {w : g.Wire}

def term (g : Graph) (w : g.Wire) (p : g.P) :=
  Tasks.answer (g.ports.packet g.input w p)

theorem Formed.next (h : c.Formed b slot m w) (r : Stable slot m s) (p : g.P) :
    Stable slot m (state b s (c.row b slot p)) ∧
      weight b s (c.row b slot p) = term g w p :=
  (h.valid p).terminal r (g.ports.packet g.input w p).2 (h.matchBits p) (g.covers g.input w p)

theorem Formed.loop (h : c.Formed b slot m w) (r : Stable slot m s) (ps : List g.P) :
    Stable slot m (state b s (ps.flatMap (c.row b slot))) ∧
      weight b s (ps.flatMap (c.row b slot)) = (ps.map (term g w)).prod := by
  induction ps generalizing s with
  | nil => exact ⟨r,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,v⟩ := h.next r p
    obtain ⟨z,rw⟩ := ih u
    rw [List.flatMap_cons,state_append,weight_append,v,rw,List.map_cons,List.prod_cons]
    exact ⟨z,rfl⟩

theorem Formed.execute (h : c.Formed b slot m w) (r : Stable slot m s) :
    Stable slot m (state b s (c.issue b slot)) ∧
      weight b s (c.issue b slot) = g.run w := by
  obtain ⟨u,v⟩ := h.loop r (List.ofFn c.order)
  refine ⟨u,v.trans ?_⟩
  rw [List.map_ofFn,List.prod_ofFn,g.run_eq]
  exact c.order.prod_comp (term g w)

end Calls
end AtgCheck.IslandRam
