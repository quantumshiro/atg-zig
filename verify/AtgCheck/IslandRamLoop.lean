import AtgCheck.IslandRamCycle

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Bounded evaluation is exactly the padded run of a one-port
RAM, including the initial write of every program and input word. -/
open Assembly

namespace Bus
variable {u : Bus}

def progressAt (u : Bus) (t : ℕ) :=
  finish u.width u.code (.initial 0,u.data) (u.guesses.take t)

def cycles (u : Bus) := u.image + 4*u.guesses.length

def sign : Phase → ℤ
  | .fetch _ r => r.done
  | _ => 0

theorem increment {t : ℕ} (h : t<u.guesses.length) :
    u.progressAt (t+1) = Assembly.advance u.width u.code (u.progressAt t) (u.head t) := by
  rw [progressAt,List.take_succ_eq_append_getElem h,finish,List.foldl_append,head,List.getD,
    List.getElem?_eq_getElem h]
  rfl

theorem progress (h : u.Initialized) {t : ℕ} (q : t ≤ u.guesses.length) :
    u.device.run (u.image + 4*t) = u.saved t (u.progressAt t) := by
  induction t with
  | zero => simpa [saved,progressAt,finish,contents] using u.init h
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Device.extend,ih (Nat.le_of_succ_le q),
      u.cycle _ q,increment q]

theorem complete (h : u.Initialized) {n : ℕ} (t : u.cycles ≤ n) :
    u.device.run n = u.saved u.guesses.length (u.progressAt u.guesses.length) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  induction j with
  | zero => exact progress h le_rfl
  | succ j ih =>
    rw [←Nat.add_assoc,Device.tick,ih (Nat.le_add_right _ _),u.pad _ le_rfl]

open Feedback

theorem value (h : u.Initialized) {z : ℕ} (t : u.cycles ≤ 2^z) :
    sign ((u.device.ram z).states (Fin.last _)) = result u.width u.code u.data u.guesses := by
  rw [Device.final,complete h t]
  simp [saved,progressAt,sign,result]

end Bus
end AtgCheck.IslandRam
