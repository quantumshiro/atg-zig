import AtgCheck.RouteAccess

/-! The follower pass and controller pass of §17.3. In the second
pass, each proposed controller value supplies the entire auxiliary
block of the first pass. The identity of the two matrices below is
valid for every choice of original blocks and every first parameter. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

namespace Bank
variable (B : Bank J K)

abbrev Blocks (A : Type) := K × A → K × A → B.Controls → B.Followers → ℂ

variable (o : Operation) (T : B.Blocks A)

def followers : Channel B.follower (B.CtxF A) where
  trial := B.readF o
  allowed y x := y.1=x.1 ∧ o.allowed y.2 x.2
  consistent y x h := by
    rcases y with ⟨p,y⟩
    rcases x with ⟨q,x⟩
    change p=q ∧ o.allowed y x at h
    rw [h.1]
    exact B.readF_same _ _ _ _ h.2
  block y x := T y.2 x.2 ((B.readC o).report x.1)

variable [Fintype J] (t z : ℂ)

def routedBlock (y x : B.CtxC A) (c : B.Controls) : ℂ :=
  if o.allowed y.2 x.2 then
    ((B.readF o (c,x.2)).term x.1 y.1 (T y.2 x.2 ((B.readC o).report c))).evaluate t
  else 0

def controllers : Channel B.controller (B.CtxC A) where
  trial _ := B.readC o
  allowed _ _ := True
  consistent _ _ _ := rfl
  block y x := B.routedBlock o T t y x

lemma replace (y x : B.CtxC A) (c d : B.Controls) (same : B.Agree o c d) :
    B.routedBlock o T t y x c = B.routedBlock o T t y x d := by
  unfold routedBlock
  rw [Trial.term_agrees (B.consult o c d same x.2),B.visible o c d same]

lemma raw_first (y x : B.Store A) :
    (B.followers o T).raw (B.splitF A) t y x =
      if y.1 = x.1 then B.routedBlock o T t y.2 x.2 x.1 else 0 := by
  simp only [Channel.raw,Matrix.of_apply,Channel.term,followers,routedBlock,
    Term.evaluate,splitF,Equiv.coe_fn_mk]
  by_cases same : y.1 = x.1
  · rw [if_pos same]
    by_cases allowed : o.allowed y.2.2 x.2.2
    · erw [if_pos allowed,if_pos (And.intro same allowed)]
    erw [if_neg allowed,if_neg (show ¬(y.1=x.1 ∧ o.allowed y.2.2 x.2.2) from fun h => allowed h.2),zero_mul]
  erw [if_neg same,if_neg (show ¬(y.1=x.1 ∧ o.allowed y.2.2 x.2.2) from fun h => same h.1),zero_mul]

/-- After taking the controller limit, the nonconstant first pass
is restored on every memory column. -/
theorem first_restored :
    (B.controllers o T t).actual (B.splitC A) = (B.followers o T).raw (B.splitF A) t := by
  ext y x
  rw [B.raw_first]
  simp only [Channel.actual,Matrix.of_apply,controllers,splitC,Equiv.refl_apply]
  erw [if_pos trivial]
  rw [B.replace o T t _ _ _ _ (B.preserved o x.1)]
  congr 1

lemma raw_second (y x : B.Store A) :
    (B.controllers o T t).raw (B.splitC A) z y x =
      ((B.readC o).term x.1 y.1 (B.routedBlock o T t y.2 x.2)).evaluate z := by
  simp only [Channel.raw,Channel.term,Matrix.of_apply,controllers,splitC,
    Equiv.refl_apply]
  erw [if_pos trivial]

theorem original (y x : B.Store A) :
    (B.followers o T).actual (B.splitF A) y x =
      if y.1=x.1 ∧ o.allowed y.2.2 x.2.2 then
        if y.2.1=x.2.1 then T y.2.2 x.2.2 ((B.readC o).report x.1)
          ((B.readF o (x.1,x.2.2)).report x.2.1)
        else 0
      else 0 := by
  simp only [Channel.actual,Matrix.of_apply,followers,splitF,Equiv.coe_fn_mk]
  congr 1

omit [Fintype J] in
lemma reportA (c : B.Controls) (x : B.Followers) (b : K × A) (n : ℕ) :
    (B.readC (.A n)).report c = (fun i => (B.controller i).unshifted) ∧
    (B.readF (.A n) (c,b)).report x = (fun i =>
      translation (if B.group i then B.μ b.1 (c true) i else B.ν b.1 c i) (x i)) := by
  constructor
  · funext i
    rw [B.report]
    rfl
  funext i
  simp only [Trial.report,readF,Instruction.report,Operation.follower,shift,
    Operation.start,Time.translated,if_true]

omit [Fintype J] in
lemma reportB (c : B.Controls) (x : B.Followers) (b : K × A) (n : ℕ) :
    (B.readC (.B n)).report c true = c true ∧
    (B.readC (.B n)).report c false = (B.controller false).unshifted ∧
    (B.readF (.B n) (c,b)).report x = (fun i =>
      if B.group i then x i else (B.follower i).unshifted) := by
  refine ⟨?_,?_,?_⟩
  · rw [B.report];rfl
  · rw [B.report];rfl
  funext i
  cases h : B.group i <;>
    simp [Trial.report,readF,Instruction.report,Operation.follower,h,shift,
      Operation.start,Time.translated]

end Bank
end AtgCheck.Route
