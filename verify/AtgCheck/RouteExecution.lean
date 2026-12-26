import AtgCheck.RouteTies

/-! The two parameter families for an entire presentation. These
definitions separate the order of operations from the metric checks
on wire positions. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical Topology
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

lemma Event.Ordered.congr [Fintype A] {D : Ports I A} {es : Schedule I A V X}
    {s : ℝ} {m n : Rules I A V X}
    (h : Ordered D s es m) (eq : ∀ e ∈ es, m e = n e) : Ordered D s es n := by
  obtain ⟨u,v,route,inner,outer⟩ := h
  refine ⟨u,v,route,inner,fun e he i j => ?_⟩
  rw [← eq e he]
  exact outer e he i j

namespace Bank
variable {B : Bank J K} {s : ℝ}

structure Execution (B : Bank J K) (A V X : Type) where
  initial : Time
  op : B.Tick A V X → Operation
  table : B.Tick A V X → Option (B.Table A V)

namespace Execution
variable (Q : Execution B A V X) {es : B.Program A V X}

def previous : B.Program A V X → Time
  | [] => Q.initial
  | e :: _ => (Q.op e).finish

def successive : B.Program A V X → Prop
  | [] => True
  | e :: rest => (Q.op e).start = Q.previous rest ∧ successive rest

def copies (es : B.Program A V X) :=
  ∀ e ∈ es, ∀ x (i j : B.Store A), i.2.2 = j.2.2 → e.seen x i = e.seen x j

variable [Fintype J]

structure Valid (es : B.Program A V X) (s : ℝ) : Prop where
  time : Q.successive es
  tied : ∀ e ∈ es, B.Tied e (Q.op e) (Q.table e)
  copy : copies es
  steps : ∀ e ∈ es, ((Q.op e).count : ℝ) ≤ s^5+2
  available : ∀ e ∈ es, B.Available (Q.op e) e.active e.step

variable (w : V → ℂ) (t : ℂ)

def firstPass : Pass B.follower (B.CtxF A) (Cell J) (B.Store A) V X where
  initial := B.stateF Q.initial
  step e := B.followers (Q.op e) (B.specialize (Q.table e) w)

def secondPass : Pass B.controller (B.CtxC A) (Cell J) (B.Store A) V X where
  initial := B.stateC Q.initial
  step e := B.controllers (Q.op e) (B.specialize (Q.table e) w) t

omit [Fintype J] in
theorem chainF (h : Q.successive es) : (Q.firstPass w).chain es := by
  induction es with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨link,good⟩ := h
    refine ⟨?_,ih good⟩
    funext a
    change (B.readF (Q.op e) a).before = _
    rw [B.leftF,link]
    cases rest with
    | nil => rfl
    | cons r rest => exact (B.rightF (Q.op r) a).symm

theorem chainC (h : Q.successive es) : (Q.secondPass w t).chain es := by
  induction es with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨link,good⟩ := h
    refine ⟨?_,ih good⟩
    funext a
    change (B.readC (Q.op e)).before = _
    rw [B.leftC _ a,link]
    cases rest with
    | nil => rfl
    | cons r rest => exact (B.rightC (Q.op r) a).symm

lemma undoC : (Q.secondPass w t).goal (B.splitC A) =
    (Q.firstPass w).raw (B.splitF A) t :=
  funext fun _ => B.first_restored ..

variable [Fintype K] [Fintype A]
variable {Q}

/-- Arbitrary finite choices of safe sizes, including small labels.
All remaining checks are on the presentation and the schedule. -/
theorem ordered (hs : 3 ≤ s) (h : Q.Valid es s)
    (smallF : ∀ e ∈ es, ∀ a : B.CtxF A, (B.readF (Q.op e) a).Sparse s)
    (smallC : ∀ e ∈ es, (B.readC (Q.op e)).Sparse s)
    (rank : ∀ g ∈ es.filterMap Event.spec, (g.rank:ℝ) ≤ allowance (B.Store A) s) :
    Ordered (B.ports A) s es (present w) := by
  have f := (Q.firstPass w).works (B.splitF A) (Q.chainF w h.time)
    (fun e he x i j eq => h.copy e he x i j (congrArg (fun a : B.CtxF A => a.2) eq)) smallF
  have g (t : ℂ) := (Q.secondPass w t).works (B.splitC A) (Q.chainC w t h.time)
    (s:=s) (fun e he x i j eq => h.copy e he x i j (congrArg Prod.snd eq))
    (fun e he _ => smallC e he)
  have second (t : ℂ) : ((Q.secondPass w t).lift (B.splitC A)).Works
      ((Q.firstPass w).raw (B.splitF A) t) s es := by
    rw [← Q.undoC w t]
    exact g t
  refine (Lift.assemble (D:=B.ports A) (K:=fun e => B.correction e w)
    (G:=fun t => (Q.secondPass w t).lift (B.splitC A)) hs f
    (fun t _ => second t) (fun e he => B.rank rank he w)
    (fun _ _ _ _ e he => local_gate (h.available e he))).congr ?_
  intro e he
  exact B.restored (h.tied e he) w

theorem smooth {a e J₀ p : ℕ} (hs : 3 ≤ s) (h : Q.Valid es s)
    (hj : (3:ℝ) ≤ J₀) (polynomial : s ≤ (J₀:ℝ)^e)
    (size : (Fintype.card J:ℝ)+2 ≤ (J₀:ℝ)^a)
    (chosenC : ∀ i, Chosen (J₀^p) (J₀^radices a e) (B.controller i))
    (chosenF : ∀ i, Chosen (J₀^p) (J₀^radices a e) (B.follower i))
    (rank : ∀ g ∈ es.filterMap Event.spec, (g.rank:ℝ) ≤ allowance (B.Store A) s) :
    Ordered (B.ports A) s es (present w) := by
  refine ordered w hs h ?_ ?_ rank
  · intro u hu x
    apply Trial.chosen _ chosenF hj (by linarith) polynomial (by linarith)
    intro i
    exact (Nat.cast_le.mpr (B.shortF _ _ _)).trans (h.steps _ hu)
  intro u hu
  have small : (Fintype.card Bool : ℝ) ≤ (J₀:ℝ)^a := by
    rw [Fintype.card_bool]
    push_cast
    linarith only [size,Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  apply Trial.chosen _ chosenC hj (by linarith) polynomial small
  intro i
  exact (Nat.cast_le.mpr (B.shortC _ _)).trans (h.steps _ hu)

end Execution
end Bank
end AtgCheck.Route
