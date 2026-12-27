import AtgCheck.IslandRamOpcode

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Accumulator, absolute program counter, halt flag and sign.
Padding after a halt is checked one slot per tick. -/
namespace Assembly

structure Registers where
  pc : ℕ
  acc : ℕ
  sign : ℤ
  halt : Bool

namespace Registers
def initial (a : ℕ) : Registers := ⟨0,a,1,false⟩
def bad : Registers := ⟨0,0,0,true⟩
def done (r : Registers) := if r.halt then r.sign else 0
def pad (r : Registers) (g : ℕ) := if g=0 then r else bad

def act (r : Registers) (b : ℕ) (a : Act) (v : ℕ) : Registers :=
  let s : State := ⟨r.acc,fun _ => v⟩
  ⟨r.pc+1,(s.update b a).acc,r.sign*s.weight a,false⟩

def dispatch (r : Registers) (b : ℕ) (i : Op) (g v : ℕ) : Registers :=
  match i with
  | .guess => if g < 2^b then ⟨r.pc+1,g,r.sign,false⟩ else bad
  | .reject => bad
  | .accept => if g=0 then {r with halt:=true} else bad
  | .branch k => if g=0 then {r with pc:=if r.acc=0 then k else r.pc+1} else bad
  | .act a => if g=0 then r.act b a v else bad

def tick (r : Registers) (b : ℕ) (i : Op) (g v : ℕ) : Registers :=
  if r.halt then r.pad g else r.dispatch b i g v
end Registers

def operand : Op → ℕ
  | .act (.load i) | .act (.follow i) | .act (.store i) | .act (.add i)
  | .act (.sub i) | .act (.band i) | .act (.bor i) => i
  | _ => 0

def indirect : Op → Bool
  | .act (.follow _) => true
  | _ => false

def address (i : Op) (m : Mem) := if indirect i then m (operand i) else operand i

def writing (r : Registers) (g : ℕ) (i : Op) : Bool :=
  !r.halt && g==0 && match i with
    | .act (.store _) => true
    | _ => false

def after (r : Registers) (m : Mem) (g : ℕ) (i : Op) : Mem :=
  if writing r g i then Function.update m (address i m) r.acc else m

abbrev Snapshot := Registers × Mem

def step (b : ℕ) (q : Snapshot) (g : ℕ) (i : Op) : Snapshot :=
  (q.1.tick b i g (q.2 (address i q.2)),after q.1 q.2 g i)

def advance (b : ℕ) (p : ROM) (q : Snapshot) (g : ℕ) :=
  step b q g (instr p q.1.pc)

def finish (b : ℕ) (p : ROM) (q : Snapshot) (gs : Tape) : Snapshot :=
  gs.foldl (advance b p) q

def result (b : ℕ) (p : ROM) (m : Mem) (gs : Tape) : ℤ :=
  (finish b p (.initial 0,m) gs).1.done

def remained (b : ℕ) (z : Code) (q : Snapshot) (gs : Tape) :=
  if q.1.halt then if gs=zeros gs.length then q.1.sign else 0
  else q.1.sign * run b ⟨q.1.acc,q.2⟩ z gs

lemma act (b : ℕ) (r : Registers) (h : r.halt=false) (m : Mem) (a : Act) :
    step b (r,m) 0 (.act a) =
    let s : State := ⟨r.acc,m⟩
    (⟨r.pc+1,(s.update b a).acc,r.sign * s.weight a,false⟩,(s.update b a).mem) := by
  cases a <;> simp [step,Registers.tick,Registers.dispatch,Registers.act,h,
    State.update,State.put,State.weight,after,writing,operand,indirect,address]

end Assembly
end AtgCheck.IslandRam
