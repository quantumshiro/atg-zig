import AtgCheck.RouteOperations

/-! Which digits can the physical operator consult? In particular,
while computing phase A reads, the mask is completely absent from
the physical transition. It occurs only in its basis changes. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

namespace Radix.Instruction
variable {D : Radix} {r s : Instruction D} {x y x' y' d : D.Label}

structure Compatible (r s : Instruction D) : Prop where
  mode : r.mode = s.mode
  count : r.count = s.count
  mask : r.mode = .reset → r.mask = s.mask

lemma Compatible.refl : Compatible r r := ⟨rfl,rfl,fun _ => rfl⟩

lemma Compatible.symm (h : Compatible r s) : Compatible s r :=
  ⟨h.mode.symm,h.count.symm,fun g => (h.mask (h.mode.trans g)).symm⟩

lemma Compatible.proposal (h : Compatible r s) (p : r.suggests x y d) :
    s.suggests x y d ∧ r.toll x d = s.toll x d := by
  cases m : r.mode with
  | idle =>
    simp only [suggests,toll,← h.mode,m] at p ⊢
    exact ⟨p,trivial⟩
  | read =>
    simp only [suggests,toll,← h.mode,m,← h.count] at p ⊢
    exact ⟨p,trivial⟩
  | reset =>
    simp only [suggests,toll,← h.mode,m,← h.mask m] at p ⊢
    exact ⟨p,trivial⟩

lemma transport (p : r.suggests x y d) (fixed : Radix.chord x' = Radix.chord y')
    (eq : r.mode = .idle → x' = y')
    (before : r.mode ≠ .idle → detour x = detour x')
    (after : r.mode ≠ .idle → detour y = detour y') :
    r.suggests x' y' d ∧ r.toll x d = r.toll x' d := by
  by_cases idle : r.mode = .idle
  · have h := (p.unused idle).2
    simp [suggests,toll,idle,eq idle,h]
  exact p.locality (before idle) (after idle) fixed

end Radix.Instruction

namespace Trial
variable {D : J → Radix} [Fintype J]
variable {r s : Trial D} {x y x' y' d : Digits D}

lemma term_agrees (h : ∀ i, (r i).Compatible (s i)) (f : Digits D → ℂ) :
    r.term x y f = s.term x y f := by
  by_cases hit : ∃ d, r.suggests x y d
  · obtain ⟨d,t⟩ := hit
    have u : s.suggests x y d := fun i => ((h i).proposal (t i)).1
    rw [t.term,u.term]
    exact congrArg (Event.Term.mk (f d)) (sum_congr rfl fun i _ => ((h i).proposal (t i)).2)
  have miss : ¬ ∃ d, s.suggests x y d := by
    rintro ⟨d,t⟩
    exact hit ⟨d,fun i => ((h i).symm.proposal (t i)).1⟩
  rw [term,term,dif_neg hit,dif_neg miss]

lemma move (p : r.suggests x y d)
    (fixed : ∀ i, Radix.chord (x' i) = Radix.chord (y' i))
    (eq : ∀ i, (r i).mode = .idle → x' i = y' i)
    (before : ∀ i, (r i).mode ≠ .idle → detour (x i) = detour (x' i))
    (after : ∀ i, (r i).mode ≠ .idle → detour (y i) = detour (y' i)) :
    r.suggests x' y' d ∧ r.toll x d = r.toll x' d := by
  have e (i) := Instruction.transport (p i) (fixed i) (eq i) (before i) (after i)
  exact ⟨fun i => (e i).1,sum_congr rfl fun i _ => (e i).2⟩

end Trial

namespace Bank
variable (B : Bank J K) (o : Operation) (c d : B.Controls)

def Agree := ∀ i, o.control i → c i = d i

lemma report (i : Bool) :
    (B.readC o).report c i = if o.control i then c i else (B.controller i).unshifted := by
  cases h : o.control i <;> simp [Trial.report,readC,h,Instruction.report]

lemma preserved : B.Agree o c ((B.readC o).report c) := by
  intro i h
  rw [B.report,if_pos h]

lemma visible (h : B.Agree o c d) : (B.readC o).report c = (B.readC o).report d := by
  funext i
  rw [B.report,B.report]
  split
  next yes => exact h _ yes
  rfl

lemma proposal {x : B.Controls} (p : (B.readC o).suggests c d x) :
    (B.readC o).report x = x := by
  funext i
  rw [B.report]
  split
  · rfl
  next h => exact (p.unused (i:=i) (by simp [readC,h])).2.symm

lemma consult (h : B.Agree o c d) (x : K × A) (i : J) :
    (B.readF o (c,x) i).Compatible (B.readF o (d,x) i) := by
  refine ⟨rfl,rfl,?_⟩
  intro reset
  cases o with
  | resetF =>
    have eq : c = d := funext fun b => h b rfl
    rw [eq]
  | resetE =>
    simp only [readF,shift,Operation.start,Time.translated]
    rw [h true rfl]
    cases B.group i <;> rfl
  | A n | B n | alone n =>
    cases g : B.group i <;> simp [readF,Operation.follower,g] at reset

end Bank
end AtgCheck.Route
