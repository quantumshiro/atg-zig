import AtgCheck.IslandRamPhase

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Simulation of a full instruction by its four rows. A store is
the only step that can modify data. Code remains read-only. -/
open Assembly
namespace Bus
variable (u : Bus) {t : ℕ} (r : Registers) (m : Mem)

def saved (t : ℕ) (q : Snapshot) : Phase × Mem := (.fetch t q.1,u.storage q.2)

theorem firstCycle (h : t < u.guesses.length) :
    u.device.transition (u.saved t (r,m)) =
    (.arg t r (u.storage m (2*u.pc r)),u.storage m) := by
  apply Device.read
  exact if_pos h

theorem secondCycle :
    u.device.transition (.arg t r (u.storage m (2*u.pc r)),u.storage m) =
    (.pointer t r (instr u.code r.pc),u.storage m) := by
  apply Device.read
  rw [←u.pair m r]
  rfl

theorem pointer (i : Op) :
    u.device.transition (.pointer t r i,u.storage m) =
    (.commit t r i (Assembly.address i m),u.storage m) := by
  apply Device.read
  simp [action,device,address,Assembly.address,load]

theorem commit (i : Op) :
    u.device.transition (.commit t r i (Assembly.address i m),u.storage m) =
    u.saved (t+1) (step u.width (r,m) (u.head t) i) := by
  simp only [Device.transition,device,action,address,load,saved,step,after]
  split
  · exact congrArg (Prod.mk _) (u.store _ _ _)
  rw [←u.load m (Assembly.address i m),Function.update_eq_self]

theorem cycle (q : Snapshot) (h : t < u.guesses.length) :
    u.device.transition^[4] (u.saved t q) =
      u.saved (t+1) (Assembly.advance u.width u.code q (u.head t)) := by
  obtain ⟨s,d⟩ := q
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [u.firstCycle _ _ h,u.secondCycle,u.pointer,u.commit]
  rfl

theorem pad (q : Snapshot) (h : u.guesses.length ≤ t) :
    u.device.transition (u.saved t q) = u.saved t q := by
  apply Device.read
  exact if_neg (Nat.not_lt.mpr h)

end Bus
end AtgCheck.IslandRam
