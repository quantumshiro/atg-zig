import AtgCheck.IslandRamStorage

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Initial writes followed by four accesses for each public slot.
A direct instruction uses a harmless read on the pointer cycle.
Padding reads do not change the state or the memory. -/
open Assembly

namespace Bus
inductive Phase
  | boot (i : ℕ)
  | fetch (t : ℕ) (r : Registers)
  | arg (t : ℕ) (r : Registers) (tag : ℕ)
  | pointer (t : ℕ) (r : Registers) (op : Op)
  | commit (t : ℕ) (r : Registers) (op : Op) (dst : ℕ)

variable (u : Bus)

def cursor (j : ℕ) : Phase :=
  if j < u.image then .boot j else .fetch 0 (.initial 0)

def pc (r : Registers) := if r.pc < u.code.length then r.pc else 0
def decodeAt (r : Registers) (tag arg : ℕ) : Op :=
  if r.pc < u.code.length then decode (tag,arg) else .reject

def head (t : ℕ) := u.guesses.getD t 0

def address : Phase → ℕ
  | .boot j => j
  | .fetch _ r => 2*u.pc r
  | .arg _ r _ => 2*u.pc r+1
  | .pointer _ _ i => u.beginData (operand i)
  | .commit _ _ _ dst => u.beginData dst

def action : Phase → ℕ → Phase × ℕ
  | .boot j,_ => (u.cursor (j+1),u.contents j)
  | .fetch t r,v =>
    if t < u.guesses.length then (.arg t r v,v) else (.fetch t r,v)
  | .arg t r tag,v => (.pointer t r (u.decodeAt r tag v),v)
  | .pointer t r op,v => (.commit t r op (if indirect op then v else operand op),v)
  | .commit t r op _,v =>
    let g := u.head t
    (.fetch (t+1) (r.tick u.width op g v),if writing r g op then r.acc else v)

def device : Device Phase := ⟨u.cursor 0,u.address,u.action⟩

theorem boot (i : ℕ) (h : i ≤ u.image) :
    u.device.run i = (u.cursor i,u.loaded i) := by
  induction i with
  | zero => rw [Device.start,first];rfl
  | succ j ih =>
    rw [Device.tick,ih (Nat.le_of_succ_le h),advance]
    rw [show u.cursor j = .boot j from if_pos h]
    rfl

theorem init (h : u.Initialized) :
    u.device.run u.image = (.fetch 0 (.initial 0),u.contents) := by
  rw [boot _ _ le_rfl,initialized _ h,cursor,if_neg (lt_irrefl _)]

theorem pair (m : Mem) (r : Registers) :
    u.decodeAt r (u.storage m (2*u.pc r)) (u.storage m (2*u.pc r+1)) = instr u.code r.pc := by
  by_cases h : r.pc < u.code.length
  · rw [decodeAt,if_pos h,pc,if_pos h,u.fetch m _ h]
    rfl
  rw [decodeAt,if_neg h,instr,Assembly.read,List.getD,List.getElem?_eq_none (not_lt.mp h)]
  rfl

end Bus
end AtgCheck.IslandRam
