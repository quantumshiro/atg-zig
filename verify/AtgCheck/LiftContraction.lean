import AtgCheck.LiftPlacement

/-! Lifting a structural degree or lane plan preserves each nonzero
path exactly once. This includes both signs and arbitrary padding. -/
noncomputable section
namespace AtgCheck.Lift.Placement
open Tasks Finset Repack
open scoped Classical
local instance : Zero Bool := ⟨false⟩

variable {I J V D H : Type} {p : Pad I J} {r : Relay p}
  {s : Schedule V D H} (a : Placement r s)
  [Fintype H] [Fintype V] [Fintype D]

def source (x : I → Bool) := ∏ v, (a.old v).eval (a.input x v)
def target (y : J → Bool) :=
  if zeros p y then ∏ h, (s.node h).eval (a.args y h) else 0

theorem localize (y : J → Bool) :
    a.target y = if r.linked y then a.source (p.pull y) else 0 := by
  simp only [target,s.regroup,a.relay,Fintype.prod_ite_zero,prod_const_one,mul_ite,
    mul_one,mul_zero,← ite_and,← a.links]
  by_cases h : r.linked y
  · rw [if_pos h,if_pos h]
    have eq : p.push (p.pull y) = y := funext (r.sound h)
    exact prod_congr rfl fun v _ => by
      simpa only [eq] using a.reached (p.pull y) v
  rw [if_neg h,if_neg h]

theorem exact (x : I → Bool) : a.target (p.push x) = a.source x := by
  rw [a.localize,if_pos (show r.linked (p.push x) from r.check_push x),p.back]

theorem recover {y : J → Bool} (h : a.target y ≠ 0) :
    ∃! x, p.push x = y ∧ a.source x = a.target y := by
  have ok : r.linked y := by
    by_contra no
    exact h ((a.localize y).trans (if_neg no))
  exact ⟨p.pull y,⟨funext (r.sound ok),((a.localize y).trans (if_pos ok)).symm⟩,
    fun _ hx => p.uniq.mp (hx.1.trans (funext (r.sound ok)).symm)⟩

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem contract {R : Type} [AddCommMonoid R] (q : ℤ → R) (z : q 0 = 0) :
    (∑ y, q (a.target y)) = ∑ x, q (a.source x) := by
  rw [← r.contraction (fun x => q (a.source x))]
  refine sum_congr rfl fun y _ => ?_
  rw [a.localize,apply_ite q,z]

theorem preserved :
    (∑ y, a.target y) = (∑ x, a.source x) ∧
    (∑ y, |a.target y|) = ∑ x, |a.source x| :=
  ⟨a.contract id rfl,a.contract abs abs_zero⟩

end AtgCheck.Lift.Placement
