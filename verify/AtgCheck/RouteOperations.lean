import AtgCheck.RoutePass

/-! The schedule of §17.3. A negative counter reaches zero at the
first reset. The two resets advance different controller counters.
All masks are removed before arbitrary slot mixing in phase B. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

inductive Time where
  | A (remaining : ℕ)
  | between
  | B (elapsed : ℕ)
  | alone (elapsed : ℕ)
  deriving DecidableEq

inductive Operation where
  | A (remainingAfter : ℕ)
  | resetF
  | resetE
  | B (elapsed : ℕ)
  | alone (elapsed : ℕ)
  deriving DecidableEq

namespace Operation

def start : Operation → Time
  | .A n => .A (n+1)
  | .resetF => .A 0
  | .resetE => .between
  | .B n => .B n
  | .alone n => .alone n

def finish : Operation → Time
  | .A n => .A n
  | .resetF => .between
  | .resetE => .B 0
  | .B n => .B (n+1)
  | .alone n => .alone (n+1)

/-- true names controller C, false names controller D. -/
def control : Operation → Bool → Bool
  | .A _, _ => false
  | .resetF, _ => true
  | _, b => b

/-- true names a scalar of E, false one of F. -/
def follower : Operation → Bool → Mode
  | .A _, _ => .read
  | .resetF, false => .reset
  | .resetE, true => .reset
  | .B _, true => .read
  | _, _ => .idle

def allowed : Operation → K × A → K × A → Prop
  | .A _, y, x => y.1 = x.1
  | .resetF, y, x => y = x
  | .resetE, y, x => y = x
  | _, _, _ => True

def count : Operation → ℕ
  | .A n => n+1
  | .resetF => 0
  | .resetE => 1
  | .B n => n+2
  | .alone n => n

end Operation

namespace Time

def ctrl : Time → Bool → ℤ
  | .A _, _ => 0
  | .between, _ => 1
  | .B n, true => n+2
  | .B _, false => 1
  | .alone n, true => n
  | .alone _, false => 0

def follow : Time → Bool → ℤ
  | .A n, _ => -(n:ℤ)
  | .B n, true => n
  | _, _ => 0

def translated : Time → Bool → Bool
  | .A _, _ => true
  | .between, b => b
  | _, _ => false

end Time

/-- The index family J can be empty, or divided arbitrarily into
the E and F groups. Each slot has its own independent masks. -/
structure Bank (J K : Type) where
  controller : Bool → Radix
  follower : J → Radix
  group : J → Bool
  μ : K → (controller true).Label → Digits follower
  ν : K → Digits controller → Digits follower

namespace Bank
variable (B : Bank J K)

abbrev Controls := Digits B.controller
abbrev Followers := Digits B.follower
abbrev Store (A : Type) := B.Controls × B.Followers × (K × A)
abbrev CtxF (A : Type) := B.Controls × K × A
abbrev CtxC (A : Type) := B.Followers × K × A

def splitF (A : Type) : Decomposition B.follower (B.Store A) (B.CtxF A) :=
  ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
def splitC (A : Type) : Decomposition B.controller (B.Store A) (B.CtxC A) :=
  Equiv.refl _

def shift (t : Time) (k : K) (c : B.Controls) : B.Followers := fun i =>
  if t.translated (B.group i) then
    if B.group i then B.μ k (c true) i else B.ν k c i
  else (B.follower i).unshifted

def stateF (t : Time) (a : B.CtxF A) : States B.follower := fun i =>
  ⟨B.shift t a.2.1 a.1 i,t.follow (B.group i)⟩
def stateC (t : Time) (_ : B.CtxC A) : States B.controller := fun i =>
  ⟨(B.controller i).unshifted,t.ctrl i⟩

def readF (o : Operation) (a : B.CtxF A) : Trial B.follower := fun i =>
  ⟨o.follower (B.group i),B.shift o.start a.2.1 a.1 i,o.start.follow (B.group i)⟩
def readC (o : Operation) : Trial B.controller := fun i =>
  ⟨if o.control i then .read else .idle,(B.controller i).unshifted,o.start.ctrl i⟩

lemma readF_same (o : Operation) (c : B.Controls) (x y : K × A)
    (h : o.allowed y x) : B.readF o (c,y) = B.readF o (c,x) := by
  funext i
  cases o <;> simp only [Operation.allowed] at h
  · simp [readF,h]
  · rw [h]
  · rw [h]
  · simp [readF,shift,Operation.start,Time.translated]
  simp [readF,shift,Operation.start,Time.translated]

@[simp] lemma leftF (o : Operation) (a : B.CtxF A) :
    (B.readF o a).before = B.stateF o.start a := by
  funext i
  cases o <;> cases h : B.group i <;>
    simp [Trial.before,Instruction.before,readF,stateF,Operation.start,
      Operation.follower,h,Time.follow]

@[simp] lemma rightF (o : Operation) (a : B.CtxF A) :
    (B.readF o a).after = B.stateF o.finish a := by
  funext i
  cases o <;> cases h : B.group i <;>
    simp [Trial.after,Instruction.after,Instruction.before,readF,stateF,
      Operation.start,Operation.finish,Operation.follower,h,Time.follow,shift,Time.translated]

lemma leftC (o : Operation) (a : B.CtxC A) :
    (B.readC o).before = B.stateC o.start a := by
  funext i
  cases o <;> cases i <;> rfl

lemma rightC (o : Operation) (a : B.CtxC A) :
    (B.readC o).after = B.stateC o.finish a := by
  funext i
  cases o <;> cases i <;>
    simp [Trial.after,Instruction.after,Instruction.before,readC,stateC,
      Operation.start,Operation.finish,Operation.control,Time.ctrl]
  omega

lemma shortF (o : Operation) (a : B.CtxF A) (i : J) :
    ((B.readF o a i).count).natAbs ≤ o.count := by
  cases o <;> cases h : B.group i <;>
    simp [readF,h,Operation.start,Time.follow,Operation.count] <;> omega

lemma shortC (o : Operation) (i : Bool) : ((B.readC o i).count).natAbs ≤ o.count := by
  cases o <;> cases i <;> simp [readC,Operation.start,Time.ctrl,Operation.count]
  omega

end Bank
end AtgCheck.Route
