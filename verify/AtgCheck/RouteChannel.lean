import AtgCheck.RouteJoint

/-! A full read or reset across many digit groups and an auxiliary
matrix. The trial may depend on the auxiliary coordinates, including
controller labels while the followers are encoded. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical Topology
open Finset Radix Event
variable {I M A X V : Type} {D : I → Radix}

abbrev Decomposition (D : I → Radix) (M A : Type) := M ≃ Digits D × A

structure Channel (D : I → Radix) (A : Type) where
  trial : A → Trial D
  allowed : A → A → Prop
  consistent : ∀ i j, allowed i j → trial i = trial j
  block : A → A → Digits D → ℂ

namespace Channel
variable (F : Channel D A) (E : Decomposition D M A)

def left (x : A) := (F.trial x).before
def right (x : A) := (F.trial x).after

def permute (r : A → States D) : (Digits D × A) ≃ (Digits D × A) where
  toFun x := ((r x.2).permute x.1,x.2)
  invFun x := ((r x.2).permute.symm x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype I]

def code (r : A → States D) : Encoding M where
  permutation := E.trans ((permute r).trans E.symm)
  gamma x := (r (E x).2).gamma (E x).1

@[simp] lemma reindex (r : A → States D) (x : M) :
    E ((code E r).permutation x) = ((r (E x).2).permute (E x).1,(E x).2) :=
  E.apply_symm_apply _

/-- The unencoded matrix has full blocks on the auxiliary space but
is diagonal on the collection of scalar coordinates. -/
def actual : Matrix M M ℂ := Matrix.of fun y x =>
  if F.allowed (E y).2 (E x).2 then
    if (E y).1 = (E x).1 then
      F.block (E y).2 (E x).2 ((F.trial (E x).2).report (E x).1)
    else 0
  else 0

def term (y x : M) : Term :=
  if F.allowed (E y).2 (E x).2 then
    (F.trial (E x).2).term (E x).1 (E y).1 (F.block (E y).2 (E x).2)
  else ⟨0,0⟩

def raw (t : ℂ) := Matrix.of fun y x => (F.term E y x).evaluate t

def bad (x : M) := ¬ (F.trial (E x).2).good (E x).1

theorem regular (y x : M) (h : ¬ F.bad E x) :
    (readTerm (code E F.left) (code E F.right) (F.term E) y x).Safe (F.actual E y x) := by
  have safe := not_not.mp h
  simp only [readTerm,term,actual,Matrix.of_apply,reindex]
  split
  next yes =>
    have same := F.consistent _ _ yes
    simp only [code,left,right,same]
    exact Trial.safe _ safe
  next no =>
    exact ⟨fun h => (h rfl).elim,by simp [Term.constant,Term.shift]⟩

variable [Fintype M]

theorem limit (y x : M) (h : ¬ F.bad E x) :
    Filter.Tendsto (fun t =>
      (((code E F.right).basis t).read * F.raw E t * ((code E F.left).basis t).write) y x)
      (𝓝[≠] 0) (𝓝 (F.actual E y x)) := by
  simp only [raw,read_term]
  exact (F.regular E y x h).limit

end Channel
end AtgCheck.Route
