import AtgCheck.IslandRamAbsolute
import AtgCheck.TagMemory

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A public sequence of one-port memory steps. The same local
transition defines both execution and the constraints in the tagged
memory checker. -/
open Feedback

structure Device (S : Type) where
  initial : S
  address : S → ℕ
  action : S → ℕ → S × ℕ

namespace Device
variable {S : Type} (d : Device S)

def transition (q : S × Mem) : S × Mem :=
  let i := d.address q.1
  let p := d.action q.1 (q.2 i)
  (p.1,Function.update q.2 i p.2)

lemma read {s t : S} {m : Mem}
    (h : d.action s (m (d.address s)) = (t,m (d.address s))) :
    d.transition (s,m) = (t,m) := by
  simp [transition,h]

def ram (z : ℕ) : RAM S ℕ ℕ z :=
  ⟨d.initial,fun _ => d.address,fun _ => d.action⟩

def run (t : ℕ) := d.transition^[t] (d.initial,fun _ => 0)

theorem start : d.run 0 = (d.initial,fun _ => 0) := rfl

theorem tick (n : ℕ) : d.run (n+1) = d.transition (d.run n) :=
  Function.iterate_succ_apply' ..

theorem extend (n m : ℕ) : d.run (n+m) = d.transition^[m] (d.run n) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

theorem execute {z : ℕ} (i : Memory.Tick z) (q : S × Mem) :
    (d.ram z).execute i q = d.transition q := by
  apply Prod.ext
  · rfl
  funext j
  simp [ram,RAM.execute,transition,Function.update_apply,eq_comm]

theorem recorded {z : ℕ} (i : RAM.Clock z) :
    (d.ram z).run i = d.run i.val := by
  induction i using Fin.induction with
  | zero => exact (d.ram z).start
  | succ i ih => rw [RAM.next,d.execute,ih,Fin.val_succ,d.tick];rfl

theorem final (z : ℕ) : (d.ram z).states (Fin.last _) = (d.run (2^z)).1 :=
  congrArg Prod.fst (d.recorded _)

end Device
end AtgCheck.IslandRam
