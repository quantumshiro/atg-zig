import AtgCheck.RouteAgenda

/-! Assemble a single checked event list. There are exactly two
inserted steps in the general case and none for phase B alone. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}
variable {T : Labels (Letters r t)}

namespace Script
variable [Fintype J] (D : Script B A V T)

def initial (P : Drawing) (s : ℝ) : B.Program A V T.Entry := roll (D.readA P s) []

def across (P : Drawing) (s : ℝ) : B.Program A V T.Entry :=
  if P.single then D.initial P s else pauseE B A V T P s :: pauseF B A V T P s :: D.initial P s

def program (P : Drawing) (s : ℝ) : B.Program A V T.Entry := roll (D.readB P s) (D.across P s)

theorem count (P : Drawing) (s : ℝ) :
    (D.program P s).length = r+t + if P.single then 0 else 2 := by
  rw [program,roll_length,across]
  split <;> simp [initial,roll_length] <;> omega

theorem factors (P : Drawing) (s : ℝ) :
    (D.program P s).filterMap Event.spec = (D.product P.single).stages := by
  have middle : (D.across P s).filterMap Event.spec = (D.initial P s).filterMap Event.spec := by
    unfold across
    split
    · rfl
    simp only [List.filterMap_cons,pauseE,pauseF,packet]
  rw [program,roll_spec (g:=fun i => D.gate P.single (.inr i)) (fun _ => rfl),
    middle,initial,roll_spec (g:=fun i => D.gate P.single (.inl i)) (fun _ => rfl),
    List.filterMap_nil,List.append_nil]
  rfl

variable [Fintype K] [Fintype A]

lemma initial_ready (g : Chart T P s) (small : D.Small s) (two : P.single = false) :
    Calendar (D.execution P.single) P (T.bundle P.η).layout s (D.initial P s) ∧
      (D.execution P.single).previous (D.initial P s) = .A 0 ∧ elapsed (D.initial P s) ≤ P.last := by
  obtain ⟨ok,prev⟩ := (D.first g small).install g.large g.left (Calendar.start (Q:=D.execution P.single))
    (by simp [Execution.previous,execution,two,clockA])
    (by rw [elapsed,endCut];linarith [positive_slab g.large])
  refine ⟨ok,prev.trans (by simp [clockA]),?_⟩
  exact roll_end (show elapsed ([] : B.Program A V T.Entry) ≤ P.last by
      rw [elapsed]; linarith only [P.beginA])
    (fun i => (D.read_off _).trans_le (g.bend i))

lemma across_ready (g : Chart T P s) (small : D.Small s) :
    Calendar (D.execution P.single) P (T.bundle P.η).layout s (D.across P s) ∧
      clockB P.single 0 = (D.execution P.single).previous (D.across P s) ∧
        elapsed (D.across P s) ≤ endCut s (2/3) := by
  rw [across]
  split
  next one =>
    have eq : D.initial P s = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [initial,roll_length]
      exact g.noA one
    rw [eq]
    refine ⟨Calendar.start,?_,?_⟩
    · simp [clockB,Execution.previous,execution,one]
    rw [elapsed,endCut]
    linarith only [positive_slab g.large]
  next h =>
    have two := Bool.eq_false_iff.mpr h
    obtain ⟨ok,prev,last⟩ := D.initial_ready g small two
    have f := ok.push (D.readyF g two)
      (by rw [D.pauseF_op,prev];rfl) (last.trans (finish_clear g.large))
    refine ⟨f.push (D.readyE g two) ?_ ?_,?_,?_⟩
    · rw [D.pauseE_op,Execution.previous,D.pauseF_op]
      rfl
    · rw [elapsed,pauseF,packet_off]
      change endCut s _ ≤ beginCut s (2/3)
      unfold endCut beginCut
      linarith only [g.resets two]
    · rw [Execution.previous,D.pauseE_op,clockB,if_neg h]
      rfl
    rw [elapsed,pauseE,packet_off]

theorem calendar (g : Chart T P s) (small : D.Small s) :
    Calendar (D.execution P.single) P (T.bundle P.η).layout s (D.program P s) := by
  obtain ⟨ok,prev,last⟩ := D.across_ready g small
  exact ((D.second g small).install g.large g.right ok prev last).1

end Script
end Bank
end AtgCheck.Route
