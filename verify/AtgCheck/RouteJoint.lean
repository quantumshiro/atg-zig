import AtgCheck.RouteInstruction

/-! The joint transition of all scalars used at a step. A proposal
is an entire tuple, not an independent choice of a matrix block for
each coordinate. Enumerating it introduces no multiplicity in any
one physical entry. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event
variable {I M A X V : Type} {D : I → Radix}

abbrev Digits (D : I → Radix) := ∀ i, (D i).Label
abbrev States (D : I → Radix) := ∀ i, State (D i)
abbrev Trial (D : I → Radix) := ∀ i, Instruction (D i)

namespace States

def permute (s : States D) : Digits D ≃ Digits D where
  toFun x i := (s i).shuffle (x i)
  invFun x i := (s i).shuffle.symm (x i)
  left_inv _ := funext fun _ => Equiv.symm_apply_apply ..
  right_inv _ := funext fun _ => Equiv.apply_symm_apply ..

def gamma [Fintype I] (s : States D) (x : Digits D) := ∑ i, (s i).gamma (x i)

end States

namespace Trial
variable (r : Trial D) (x y d : Digits D)

def before : States D := fun i => (r i).before
def after : States D := fun i => (r i).after
def report : Digits D := fun i => (r i).report (x i)
def good := ∀ i, (r i).good (x i)
def suggests : Prop := ∀ i, (r i).suggests (x i) (y i) (d i)
def tries := r.suggests (r.before.permute x) (r.after.permute y) d

variable {r x y d} {d' : Digits D}

lemma suggests.unique (h : r.suggests x y d) (g : r.suggests x y d') : d = d' :=
  funext fun i => (h i).unique (g i)

lemma good.correct (h : r.good x) : r.tries x x (r.report x) :=
  fun i => Instruction.diagonal (h i)

lemma suggests.fixed (h : r.suggests x y d) (i : I) :
    Radix.chord (x i) = Radix.chord (y i) := (h i).fixed

lemma suggests.unused (h : r.suggests x y d) {i : I} (m : (r i).mode = .idle) :
    x i = y i ∧ d i = (D i).unshifted := (h i).unused m

variable [Fintype I] (r x y d)
def toll := ∑ i, (r i).toll (x i) (d i)
def spent := r.toll (r.before.permute x) d + (r.after.gamma y - r.before.gamma x)

lemma spent_eq : r.spent x y d = ∑ i, (r i).spent (x i) (y i) (d i) := by
  rw [spent,toll,States.gamma,States.gamma,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  rfl

variable {r x y d}

theorem tries.selection (h : r.tries x y d) (g : r.good x) :
    0 ≤ r.spent x y d ∧ (r.spent x y d = 0 ↔ y=x ∧ d=r.report x) := by
  have per (i) := Instruction.selection (d:=d i) (y:=y i) (g i) (h i)
  rw [spent_eq]
  have pos (i) (_ : i ∈ univ) := (per i).1
  refine ⟨sum_nonneg pos,?_⟩
  rw [sum_eq_zero_iff_of_nonneg pos]
  exact ⟨fun e => ⟨funext fun i => ((per i).2.mp (e i (mem_univ i))).1,
                    funext fun i => ((per i).2.mp (e i (mem_univ i))).2⟩,
    fun e i _ => (per i).2.mpr ⟨congrFun e.1 i,congrFun e.2 i⟩⟩

variable (r x y) (f : Digits D → ℂ)

/-- One physical entry, using both old and new detour states. -/
def term : Term := if h : ∃ d, r.suggests x y d then
    ⟨f h.choose,r.toll x h.choose⟩ else ⟨0,0⟩

variable {r x y}

lemma suggests.term (h : r.suggests x y d) :
    r.term x y f = ⟨f d,r.toll x d⟩ := by
  rw [Trial.term,dif_pos (show ∃ d, r.suggests x y d from ⟨_,h⟩)]
  have e := h.unique (Classical.choose_spec (show ∃ d, r.suggests x y d from ⟨_,h⟩))
  exact congrArg (fun z => Term.mk (f z) (r.toll x z)) e.symm

lemma term_nonzero (h : (r.term x y f).coefficient ≠ 0) :
    ∃ d, r.suggests x y d ∧ f d ≠ 0 := by
  unfold term at h
  split at h
  next p => exact ⟨_,p.choose_spec,h⟩
  exact (h rfl).elim

def decoded (r : Trial D) (x y : Digits D) :=
  (r.term (r.before.permute x) (r.after.permute y) f).shift
    (r.after.gamma y - r.before.gamma x)

theorem safe (h : r.good x) :
    (r.decoded f x y).Safe (if y=x then f (r.report x) else 0) := by
  by_cases t : ∃ d, r.tries x y d
  · obtain ⟨d,p⟩ := t
    obtain ⟨nonneg,zero⟩ := p.selection h
    have e : r.decoded f x y = ⟨f d,r.spent x y d⟩ := by
      rw [decoded,Trial.suggests.term _ p]
      rfl
    rw [e]
    refine ⟨fun _ => nonneg,?_⟩
    change (if r.spent x y d = 0 then f d else 0) = _
    by_cases same : y = x
    · subst y
      have hd := suggests.unique p h.correct
      rw [if_pos (zero.mpr ⟨rfl,hd⟩),if_pos rfl,hd]
    rw [if_neg (fun e => same (zero.mp e).1),if_neg same]
  have neq : y ≠ x := by
    intro e
    subst y
    exact t ⟨_,h.correct⟩
  unfold tries at t
  unfold decoded term
  rw [dif_neg t,if_neg neq]
  exact ⟨fun h => (h rfl).elim,by simp [Term.constant,Term.shift]⟩

end Trial
end AtgCheck.Route
