import AtgCheck.IslandRamCounter

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Correctness of linking jump targets and assembling the compact
absolute program. One pair is used for every instruction, including
the terminal trap. -/
namespace Assembly

lemma ordinary (p n : ℕ) (a : Act) (h : a ≠ .guard) :
    translate p n (.act a) = .act a := by
  cases a <;> first | rfl | contradiction

theorem next (b : ℕ) (c : Code) (q : Snapshot) (g : ℕ) (t : Tape) :
    rest b c q (g::t) = rest b c (advance b (compile c) q g) t := by
  obtain ⟨r,m⟩ := q
  rw [advance,fetch]
  change _ = rest _ _ (step _ _ _ (translate (r.pc+1) _ ((c.drop r.pc).headD _))) _
  cases h : r.halt with
  | true =>
    by_cases p : g=0
    · simp [rest,remained,step,Registers.tick,h,Registers.pad,p,zeros_cons]
    simp [step,Registers.tick,h,Registers.pad,p,halted h,zeros_cons]
  | false =>
    generalize e : c.drop r.pc = program
    cases program with
    | nil => simp [step,Registers.tick,h,Registers.dispatch,translate,live h,e]
    | cons i z =>
      rw [List.headD_cons]
      cases i with
      | guess =>
        by_cases v : g < 2^b
        · simp [rest,remained,h,e,run,step,Registers.tick,translate,Registers.dispatch,
            v,after,writing,succ e,State.put]
        simp [step,Registers.tick,h,Registers.dispatch,v,translate,live h,e,run]
      | reject => simp [live h,e,reject,step,Registers.tick,h,Registers.dispatch,translate]
      | accept =>
        by_cases v : g=0
        · subst g
          simp [rest,remained,h,e,accept,step,Registers.tick,Registers.dispatch,
            translate,apply_ite (r.sign * ·)]
        simp [live h,e,run,step,Registers.tick,h,Registers.dispatch,v,translate,zeros_cons]
      | branch d => exact branch h _ e t
      | act a =>
        by_cases u : a = .guard
        · subst a
          exact guard h e t
        rw [ordinary _ _ a u]
        exact action h e t

theorem executed (b : ℕ) (c : Code) (q : Snapshot) (t : Tape) :
    rest b c q t = (finish b (compile c) q t).1.done := by
  induction t generalizing q with
  | nil =>
    cases h : q.1.halt <;> simp [rest,remained,zeros,run,finish,Registers.done,h]
  | cons g t ih =>
    rw [next,ih]
    rfl

theorem correct (b : ℕ) (c : Code) (m : Mem) (t : Tape) :
    result b (compile c) m t = run b ⟨0,m⟩ c t := by
  rw [result,←executed]
  simp [rest,remained,Registers.initial]

end Assembly
end AtgCheck.IslandRam
