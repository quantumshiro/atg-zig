import AtgCheck.LiftEquality

/-! Read the children at their emitted positions. Only old argument
slices and the two endpoints of each equality leaf are compared.
A packet can have forced-zero bits with neither kind of child. -/
noncomputable section
namespace AtgCheck.Lift
open Tasks Finset Repack
open scoped Classical
local instance : Zero Bool := ⟨false⟩

structure Range (J : Type) where
  level : ℕ
  left : ℕ
  right : ℕ
  bit : Lanes level → J

structure Schedule (V D H : Type) where
  width : H → ℕ
  size : H → ℕ
  children : ∀ h, Fin (size h) → Child
  locate : (V ⊕ D) ≃ Σ h, Fin (size h)

variable {I J V D H : Type}

namespace Schedule
variable (s : Schedule V D H)
def atSite (k : V ⊕ D) := (s.locate k).1
def child (k : V ⊕ D) := s.children (s.locate k).1 (s.locate k).2
def node (h : H) := gate (s.width h) 0 0 (List.ofFn (s.children h))
def value (xs : H → Bits) (k : V ⊕ D) := factor (xs (s.atSite k)) 0 (s.child k)

variable [Fintype H] [Fintype V] [Fintype D]

theorem regroup (xs : H → Bits) :
    (∏ h, (s.node h).eval (xs h)) =
      (∏ v, s.value xs (.inl v)) * ∏ d, s.value xs (.inr d) := by
  rw [← Fintype.prod_sum_type (s.value xs)]
  let f (z : Σ h, Fin (s.size h)) := factor (xs z.1) 0 (s.children z.1 z.2)
  have eq : (∏ k, s.value xs k) = ∏ z, f z := s.locate.prod_comp f
  rw [eq,Fintype.prod_sigma]
  exact prod_congr rfl fun h _ => product _ _ _

end Schedule

structure Placement {p : Pad I J} (r : Relay p) (s : Schedule V D H) where
  ranges : D → Range J
  args : (J → Bool) → H → Bits
  old : V → Table
  input : (I → Bool) → V → Bits
  copied : ∀ v, (s.child (.inl v)).1 = old v
  routed : ∀ x v, (s.child (.inl v)).2.flatMap
    (route (args (p.push x) (s.atSite (.inl v))) 0) = input x v
  relayed : ∀ d, s.child (.inr d) =
    tie (ranges d).level (ranges d).left (ranges d).right
  reads : ∀ y d i,
    let xs := args y (s.atSite (.inr d))
    let j := (ranges d).bit i
    xs.getD ((ranges d).left + i.val) false = y (r.parent j) ∧
    xs.getD ((ranges d).right + i.val) false = y j
  covers : ∀ j, r.parent j ≠ j → ∃ d i, (ranges d).bit i = j

namespace Placement
variable {p : Pad I J} {r : Relay p} {s : Schedule V D H} (a : Placement r s)

def zeros (p : Pad I J) (y : J → Bool) := ∀ j, p.origin j = none → y j = 0
def agrees (y : J → Bool) (d : D) := ∀ i, y (r.parent ((a.ranges d).bit i)) = y ((a.ranges d).bit i)

theorem reached (x : I → Bool) (v : V) :
    s.value (a.args (p.push x)) (.inl v) = (a.old v).eval (a.input x v) := by
  rw [Schedule.value,factor,a.copied,a.routed]

theorem relay (y : J → Bool) (d : D) :
    s.value (a.args y) (.inr d) = if a.agrees y d then 1 else 0 := by
  rw [Schedule.value,a.relayed,compare]
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  exact iff_of_eq (congrArg₂ Eq (a.reads y d i).1 (a.reads y d i).2)

theorem links (y : J → Bool) :
    r.linked y ↔ zeros p y ∧ ∀ d, a.agrees y d := by
  constructor
  · intro h
    have fix := funext (r.sound h)
    constructor
    · intro j e
      simpa [Pad.push,e] using (congrFun fix j).symm
    intro d i
    let j := (a.ranges d).bit i
    have ok := h j
    have eq := r.step j
    cases c : p.origin j with
    | none =>
      simp only [c] at eq
      exact congrArg y eq
    | some k =>
      simp only [Relay.checks,c] at ok
      exact ok.symm
  rintro ⟨zero,good⟩ j
  cases c : p.origin j with
  | none => simpa only [Relay.checks,c] using zero j c
  | some k =>
    simp only [Relay.checks,c]
    by_cases e : r.parent j = j
    · rw [e]
    obtain ⟨d,i,rfl⟩ := a.covers j e
    exact (good d i).symm

end Placement
end AtgCheck.Lift
