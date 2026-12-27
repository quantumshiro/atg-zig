import AtgCheck.IslandDeal

/-! A local setting is guessed only in its own graph block. Each
setting and message combination has exactly one packet receipt. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Packets
abbrev Graph := Tasks.Panel.Block

structure Menu where
  Local : Type
  [finite : Fintype Local]
  plans : Local → Graph
  low : ∀ i, (plans i).T → ℕ
  fits : ∀ i, Fits (plans i) (low i)
attribute [instance] Menu.finite

namespace Menu
variable (m : Menu)
abbrev Path (i : m.Local) := Paths (make (m.fits i))
def score (i : m.Local) (p : m.Path i) := (make (m.fits i) p.1).score p.2
def signed := ∑ i, ∑ p : m.Path i, m.score i p
def count := ∑ i, ∑ p : m.Path i, |m.score i p|

theorem value : m.signed = ∑ i, (m.plans i).signed :=
  sum_congr rfl fun i _ => (complete (m.fits i)).1

theorem paths : m.count = ∑ i, (m.plans i).paths :=
  sum_congr rfl fun i _ => (complete (m.fits i)).2
end Menu

structure Descriptor (d r : ℕ) where
  cap : Fin (d*r) → ℕ
  block : Fin (d*r) → Menu
  exponent : ℤ
  negative : Bool

namespace Descriptor
variable {d r : ℕ} (s : Descriptor d r)
abbrev Local := ∀ i, (s.block i).Local
def term (q : s.Local) : Tasks.Panel.Term (Fin (d*r)) :=
  ⟨fun i => (s.block i).plans (q i),s.negative,s.exponent⟩
def cell (j : Fin r) := ∏ k : Fin d, (s.block (place s.cap (j,k))).signed
def sign : ℤ := if s.negative then -1 else 1
def value : ℚ := (2:ℚ)^s.exponent * ((s.sign * ∏ j, s.cell j:ℤ):ℚ)
def count := ∏ j : Fin r, ∏ k : Fin d, (s.block (place s.cap (j,k))).count

theorem evaluate : s.value = ∑ q, (s.term q).signed := by
  rw [value,cell_expand]
  simp only [Tasks.Panel.Term.signed,Tasks.Panel.Term.integer,Tasks.Panel.Term.sign,
    term,Menu.value,Fintype.prod_sum,mul_sum,sign,Int.cast_sum]
  exact sum_congr rfl fun _ _ => rfl
where
  cell_expand : (∏ j, s.cell j) = ∏ i, (s.block i).signed :=
    same s.cap (fun i => (s.block i).signed)

theorem population : s.count = ∑ q, (s.term q).population := by
  rw [count,same s.cap (fun i => (s.block i).count)]
  simp only [Tasks.Panel.Term.population,term,Menu.paths,Fintype.prod_sum]

end Descriptor
end AtgCheck.Islands
