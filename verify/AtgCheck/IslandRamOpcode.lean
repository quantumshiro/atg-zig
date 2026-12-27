import AtgCheck.IslandRamInput

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Two-word opcodes as consumed by the tagged CPU. This compiler
uses forward jumps only, so clipping a jump beyond the end at a
terminal rejection has no effect on an accepted trace. -/

abbrev Raw := ℕ × ℕ
abbrev ROM := List Raw

namespace Assembly

def encode (next stop : ℕ) : Op → Raw
  | .accept => (0,0)
  | .reject => (1,0)
  | .guess => (2,0)
  | .act .sign => (3,0)
  | .act (.lit v) => (4,v)
  | .act (.load i) => (5,i)
  | .act (.store i) => (6,i)
  | .act (.add i) => (7,i)
  | .act (.sub i) => (8,i)
  | .act (.band i) => (10,i)
  | .act (.bor i) => (11,i)
  | .act (.shl i) => (12,i)
  | .act (.shr i) => (13,i)
  | .act .guard => (15,stop)
  | .branch d => (15,min stop (next+d))
  | .act (.follow i) => (21,i)

def decode (i : Raw) : Op :=
  match i.1 with
  | 0 => .accept
  | 2 => .guess
  | 3 => .act .sign
  | 4 => .act (.lit i.2)
  | 5 => .act (.load i.2)
  | 6 => .act (.store i.2)
  | 7 => .act (.add i.2)
  | 8 => .act (.sub i.2)
  | 10 => .act (.band i.2)
  | 11 => .act (.bor i.2)
  | 12 => .act (.shl i.2)
  | 13 => .act (.shr i.2)
  | 15 => .branch i.2
  | 21 => .act (.follow i.2)
  | _ => .reject

def translate (next stop : ℕ) : Op → Op
  | .branch d => .branch (min stop (next+d))
  | .act .guard => .branch stop
  | i => i

theorem decode_encode (next stop : ℕ) (i : Op) :
    decode (encode next stop i) = translate next stop i := by
  cases i with
  | act a => cases a <;> rfl
  | _ => rfl

def entry (c : Code) (pc : ℕ) :=
  encode (pc+1) c.length ((c.drop pc).headD .reject)

def compile (c : Code) : ROM := List.ofFn (fun i : Fin (c.length+1) => entry c i.val)
def read (p : ROM) (pc : ℕ) := p.getD pc (1,0)
def instr (p : ROM) (pc : ℕ) := decode (read p pc)

theorem length (c : Code) : (compile c).length = c.length+1 := List.length_ofFn

lemma loaded (c : Code) (pc : ℕ) : read (compile c) pc = entry c pc := by
  by_cases q : pc < c.length+1
  · rw [read,List.getD,List.getElem?_eq_getElem (q.trans_eq (length c).symm),Option.getD_some]
    exact List.getElem_ofFn ..
  have h : c.length ≤ pc := by omega
  simp [read,compile,List.getD,q,entry,List.drop_eq_nil_of_le h,encode]

theorem fetch (c : Code) (pc : ℕ) :
    instr (compile c) pc = translate (pc+1) c.length ((c.drop pc).headD .reject) := by
  rw [instr,loaded,entry,decode_encode]

end Assembly
end AtgCheck.IslandRam
