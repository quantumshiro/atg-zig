import AtgCheck.RouteChoice
import AtgCheck.RouteMonomial

/-! A scalar can be idle, read, or reset. A proposal is determined
by the two detour states. In all three cases the chord digit stays
fixed. The lower-level square and carry computations are used here
without any per-transition regularity assumptions on bad columns. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {D : Radix} (a x y : D.Label) (z w : Fin D.u) (l k : ℤ)

inductive Mode where
  | idle
  | read
  | reset
  deriving DecidableEq

structure State (D : Radix) where
  mask : D.Label
  count : ℤ

def State.shuffle (p : State D) := Radix.shuffle p.mask p.count
def State.gamma (p : State D) := Radix.gamma p.mask p.count

structure Instruction (D : Radix) where
  mode : Mode
  mask : D.Label
  count : ℤ

namespace Instruction
variable (r : Instruction D)

def before : State D := ⟨r.mask,if r.mode = .reset then 0 else r.count⟩
def after : State D :=
  match r.mode with
  | .idle => r.before
  | .read => ⟨r.mask,r.count+1⟩
  | .reset => ⟨D.unshifted,0⟩

def good (x : D.Label) : Prop :=
  match r.mode with
  | .idle => True
  | .read => Regular r.mask r.count x
  | .reset => ¬ ambiguous r.mask x

/-- Values seen by the block. Inactive and reset positions are
represented with a fixed dummy value and carry no extra information. -/
def report (x : D.Label) :=
  if r.mode = .read then translation r.mask x else D.unshifted

def suggests (x y : D.Label) (d : D.Label) : Prop :=
  x.2 = y.2 ∧
  match r.mode with
  | .idle => x.1 = y.1 ∧ d = D.unshifted
  | .read => Suggests r.count x.1 y.1 d
  | .reset => (reset r.mask x).1 = y.1 ∧ d = D.unshifted

def toll (x d : D.Label) :=
  match r.mode with
  | .idle => 0
  | .read => integer d.2 ^ 2
  | .reset => weight r.mask (detour x)

def tries (x y d : D.Label) :=
  r.suggests (r.before.shuffle x) (r.after.shuffle y) d

def spent (x y d : D.Label) :=
  r.toll (r.before.shuffle x) d + (r.after.gamma y - r.before.gamma x)

variable {r x y} {d d' : D.Label}

lemma suggests.unique (h : r.suggests x y d) (g : r.suggests x y d') : d = d' := by
  unfold suggests at *
  cases m : r.mode <;> simp only [m] at h g
  · exact h.2.2.trans g.2.2.symm
  · exact h.2.unique g.2
  exact h.2.2.trans g.2.2.symm

lemma suggests.fixed (h : r.suggests x y d) : chord x = chord y := congrArg low h.1

lemma suggests.unused (h : r.suggests x y d) (m : r.mode = .idle) :
    x = y ∧ d = D.unshifted := by
  simp only [suggests,m] at h
  exact ⟨Prod.ext h.2.1 h.1,h.2.2⟩

/-- The same physical proposal can be evaluated with different low
digits on the two columns, provided each pair preserves that digit. -/
lemma suggests.locality {x' y' : D.Label}
    (h : r.suggests x y d) (a : detour x = detour x') (b : detour y = detour y')
    (stay : chord x' = chord y') :
    r.suggests x' y' d ∧ r.toll x d = r.toll x' d := by
  obtain ⟨first,bin⟩ := Prod.mk.inj a
  obtain ⟨other,bin'⟩ := Prod.mk.inj b
  have same : x'.2 = y'.2 :=
    full_second (bin.symm.trans ((congrArg high h.1).trans bin')) stay
  have info := h.2
  refine ⟨⟨same,?_⟩,?_⟩
  · cases m : r.mode <;> simp only [m,reset,a,first,other] at info ⊢ <;> exact info
  cases m : r.mode <;> simp only [toll,m,a]

lemma diagonal (h : r.good x) : r.tries x x (r.report x) := by
  rcases r with ⟨m,u,l⟩
  cases m with
  | idle =>
    simp [tries,suggests,report,before,after]
  | read =>
    have hit := Regular.correct (a:=u) (l:=l) (x:=x) h
    exact hit
  | reset =>
    change (encode u 0 x).2 = (encode D.unshifted 0 x).2 ∧
      (reset u (encode u 0 x)).1 = (encode D.unshifted 0 x).1 ∧ D.unshifted = D.unshifted
    rw [reset_correct,reset_out]
    exact ⟨rfl,rfl,rfl⟩

theorem selection (h : r.good x) (p : r.tries x y d) :
    0 ≤ r.spent x y d ∧ (r.spent x y d = 0 ↔ y = x ∧ d = r.report x) := by
  rcases r with ⟨m,u,l⟩
  cases m with
  | idle =>
    obtain ⟨s,e⟩ := suggests.unused p rfl
    have same : x = y := (shuffle u l).injective s
    subst y
    simp [spent,toll,after,e,report]
  | read =>
    have reg : Regular u l x := h
    have ok : Permitted u l x y d := p
    have e : (Instruction.mk .read u l).spent x y d = exponent u l x y d := by
      unfold spent exponent
      rw [← add_sub_assoc]
      rfl
    rw [e]
    exact ⟨ok.nonnegative reg,ok.survives reg⟩
  | reset =>
    change (encode u 0 x).2 = (encode D.unshifted 0 y).2 ∧
      (reset u (encode u 0 x)).1 = (encode D.unshifted 0 y).1 ∧ d = D.unshifted at p
    rw [reset_correct,reset_out,at_reset] at p
    have same := Prod.ext p.2.1 p.1
    subst y
    have e : (Instruction.mk .reset u l).spent x x d = 0 := by
      unfold spent
      rw [← add_sub_assoc]
      exact reset_exponent u x h
    rw [e]
    simp [p.2.2,report]

end Instruction
end AtgCheck.Route.Radix
