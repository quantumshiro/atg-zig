import AtgCheck.FeedbackBridgeCopy

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A selector indexes a compressed public setting, never a
private side witness. Auxiliary words and routing are determined
before the read-only source is copied. -/
namespace Catalog
variable {B X : Type} (p : Catalog B X)

abbrev Kept (E : ℕ) := {i // Trim.keep E (p.shift i)}

def header (E : ℕ) : Option (p.Kept E) → Word (p.bits+1)
  | none => Fin.cons false (fun _ => false)
  | some i => Fin.cons true (p.code i.val)

theorem canonical (E : ℕ) : Function.Injective (p.header E) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · have := congrFun h 0
    simp [header] at this
  · have := congrFun h 0
    simp [header] at this
  next i j =>
    have g : p.code i.val = p.code j.val := by
      funext n
      simpa only [header,Fin.cons_succ] using congrFun h n.succ
    exact congrArg some (Subtype.ext (p.code.injective g))

def label {m : ℕ} (E : ℕ) (h : p.bits+1 ≤ m) : Option (p.Kept E) ↪ Code m :=
  (⟨p.header E,p.canonical E⟩ : Option (p.Kept E) ↪ Word (p.bits+1)).trans (encode h)

end Catalog

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}

structure Script (p : Catalog y.Port frame.Index) where
  room : p.bits+1 ≤ s.m
  identity : u.Firmware
  work : p.Kept s.E → Output u

namespace Script
variable {p : Catalog y.Port frame.Index} (r : Script p)

def first : Output u where
  firmware := r.identity
  length := 0
  room := Nat.zero_le _
  block := dvd_zero _
  transfer := Equiv.refl _
  perm := Equiv.refl _
  stays := fun _ _ _ h => h

def book : Book u where
  Key := Option (p.Kept s.E)
  label := p.label s.E r.room
  exponent i := i.elim 0 (fun z => p.shift z.val)
  shift i := by
    cases i with
    | none => simp
    | some z =>
      change |p.shift z.val| ≤ _
      obtain ⟨a,b⟩ := z.property
      exact abs_le.mpr (by omega)
  output i := i.elim r.first r.work

def system : System frame.layout s y.a y.Port d where
  Advice := Script p
  advice := r
  run e code input := e.book.run (Copy.output code input)
  main q := y.main r.book (Copy.output q q)
  plan q := p.plan (y.main r.book (Copy.output q q))

theorem executes (q : Word d) :
    r.system.run r.system.advice (Copy.program d) q = r.book.run q :=
  congrArg r.book.run (Copy.copies q)

theorem controller (q : Word d) : r.system.controller q = r.book.run q :=
  congrArg r.book.run (Copy.self q)

theorem comparison {z : ℕ} (h : y.Reduced p z) (hv : 100*s.E+v^3 ≤ v^4)
    (q : Word d) (x : frame.Index) :
    Close z z (∑ j ∈ Icc (-((v:ℤ)^4)) ((v:ℤ)^4),
      (2:ℝ)^j * (r.system.main q).exterior j (r.system.main q).graph x)
      ((r.system.plan q).total x) :=
  h.comparison hv r.book (Copy.output q q) x

end Script

end Bridge
end AtgCheck.Feedback
