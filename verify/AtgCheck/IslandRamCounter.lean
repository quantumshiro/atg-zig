import AtgCheck.IslandRamRegisters

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Verification of absolute jumps and of the terminal zero test.
It applies to all source instruction streams, including stuck states. -/
namespace Assembly
variable {c z : Code} {b : ℕ} {r : Registers} {m : Mem} {g : ℕ}

def rest (b : ℕ) (c : Code) (q : Snapshot) (gs : Tape) :=
  remained b (c.drop q.1.pc) q gs

@[simp] lemma bad (t : Tape) :
    rest b c (.bad,m) t = 0 := by simp [rest,remained,Registers.bad]

@[simp] lemma live (h : r.halt=false) (t : Tape) :
    rest b c (r,m) t = r.sign * run b ⟨r.acc,m⟩ (c.drop r.pc) t := by
  simp [rest,remained,h]

@[simp] lemma halted (h : r.halt=true) (t : Tape) :
    rest b c (r,m) t = if t=zeros t.length then r.sign else 0 := by
  simp [rest,remained,h]

lemma succ {o : Op} (e : c.drop r.pc = o::z) : c.drop (r.pc+1) = z := by
  rw [←List.drop_drop,e]
  rfl

@[simp] lemma end_run (s : State) (t : Tape) : run b s [] t = 0 := by
  cases t <;> rfl

lemma drop_end (c : Code) (i : ℕ) : c.drop (min c.length i) = c.drop i := by
  rcases le_total c.length i with h|h
  · rw [min_eq_left h,List.drop_length,List.drop_eq_nil_of_le h]
  rw [min_eq_right h]

lemma action {a : Act} (h : r.halt=false) (e : c.drop r.pc = .act a::z) (t : Tape) :
    rest b c (r,m) (g::t) = rest b c (step b (r,m) g (.act a)) t := by
  rw [live h,e,run]
  by_cases j : g=0
  · subst g
    rw [act b r h,if_pos rfl]
    simp [rest,remained,succ e,mul_assoc]
  simp [step,Registers.tick,h,Registers.dispatch,j]

lemma branch (h : r.halt=false) (k : ℕ) (e : c.drop r.pc = .branch k::z) (t : Tape) :
    rest b c (r,m) (g::t) = rest b c
      (step b (r,m) g (.branch (min c.length (r.pc+1+k)))) t := by
  rw [live h,e,run]
  by_cases j : g=0
  · subst g
    by_cases a : r.acc = 0
    · simp [rest,remained,step,Registers.tick,h,Registers.dispatch,a,jump,after,writing,
        drop_end,←List.drop_drop,succ e]
    simp [rest,remained,step,Registers.tick,h,Registers.dispatch,a,jump,after,writing,succ e]
  simp [step,Registers.tick,h,Registers.dispatch,j]

lemma guard (h : r.halt=false) (e : c.drop r.pc = .act .guard::z) (t : Tape) :
    rest b c (r,m) (g::t) = rest b c (step b (r,m) g (.branch c.length)) t := by
  rw [live h,e,run]
  by_cases j : g=0
  · subst g
    by_cases a : r.acc = 0
    · simp [rest,remained,step,Registers.tick,h,Registers.dispatch,a,State.weight]
    simp [rest,remained,step,Registers.tick,h,Registers.dispatch,a,State.weight,
      State.update,after,writing,succ e]
  simp [step,Registers.tick,h,Registers.dispatch,j]

end Assembly
end AtgCheck.IslandRam
