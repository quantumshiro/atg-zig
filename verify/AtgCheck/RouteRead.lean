import AtgCheck.RoutePermutation

/-! Sloped reads in §17.3. The nonnegative square is derived for
*every* permitted proposal in a regular column, even if the decoded
outgoing scalar differs from its input. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {D : Radix} (a x y : D.Label) (z w : Fin D.u) (l k : ℤ)

def margin (D : Radix) (l : ℤ) : ℕ := 10 * (1 + l.natAbs) * D.v

def Regular (a : D.Label) (l : ℤ) (x : D.Label) : Prop :=
  D.v = 1 ∨ (lo a (shifted a x) + D.margin l ≤ integer (shifted a x) ∧
    integer (shifted a x) + D.margin l < hi a (shifted a x))

/-- The special case V=1 sends a small scalar entirely by detour
and excludes no columns, even if the margin exceeds the order. -/
lemma Regular.stays {a x : D.Label} {l : ℤ} (h : Regular a l x) (d : Fin D.v)
    {j : ℤ} (hj : 0 ≤ j ∧ j < D.v) :
    Inside a (shifted a x) (integer (shifted a x)+l*integer d+j) := by
  rcases h with small|h
  · have g : integer d = 0 := by have := range d; omega
    have b : j = 0 := by omega
    rw [g,b,mul_zero,add_zero,add_zero]
    exact inside a _
  have b : |l*integer d| ≤ |l| * (D.v:ℤ) := by
    rw [abs_mul,abs_of_nonneg (range d).1]
    exact mul_le_mul_of_nonneg_left (range _).2.le (abs_nonneg _)
  have b' := abs_le.mp b
  have p : 0 ≤ |l| * (D.v:ℤ) := by positivity
  unfold margin at h
  push_cast at h
  unfold Inside
  constructor <;> linarith only [h.1,h.2,b'.1,b'.2,hj.1,hj.2,p]

variable {a x y z w l}

lemma Regular.current (h : Regular a l x) :
    integer (encode a l x).1 =
      integer (shifted a x) + l * integer (translation a x).2 := by
  have p := h.stays (translation a x).2 (j:=0) ⟨le_rfl,by exact_mod_cast D.hv⟩
  rw [add_zero] at p
  exact no_wrap _ _ _ p

lemma Regular.next (h : Regular a l x) :
    integer (encode a (l+1) x).1 =
      integer (shifted a x) + (l+1) * integer (translation a x).2 := by
  have p := h.stays (translation a x).2 (range (translation a x).2)
  apply no_wrap
  rw [add_mul,one_mul,← add_assoc]
  exact p

/-- Uses only z and the next value w, both visiting the operation. -/
def Suggests (l : ℤ) (z w : Fin D.u) (d : D.Label) : Prop :=
  integer d.2 = integer w - integer z ∧
  integer d.1 = integer z - l * integer d.2

def Permitted (a : D.Label) (l : ℤ) (x y d : D.Label) : Prop :=
  x.2 = y.2 ∧ Suggests l (encode a l x).1 (encode a (l+1) y).1 d

lemma Suggests.unique {d d' : D.Label} (h : Suggests l z w d) (g : Suggests l z w d') :
    d = d' := by
  have k := h.1.trans g.1.symm
  exact Prod.ext (eq (by rw [h.2,g.2,k])) (eq k)

lemma Regular.correct (h : Regular a l x) :
    Permitted a l x x (translation a x) := by
  refine ⟨rfl,?_,?_⟩
  · rw [h.current,h.next]
    ring
  rw [h.current]
  change integer (shifted a x) = _
  ring

variable {d : D.Label}

lemma Permitted.carries (p : Permitted a l x y d) (h : Regular a l x) :
    carry a (shifted a y) = carry a (shifted a x) := by
  have H : Inside a (shifted a x) (integer (encode a (l+1) y).1) := by
    have t := h.stays (translation a x).2 (range d.2)
    rw [← h.current,p.2.1,add_sub_cancel] at t
    exact t
  rw [← carry_encoded a y (l+1)]
  exact (side_agreement _ _ _ H).2.2

lemma Permitted.keeps (p : Permitted a l x y d) (h : Regular a l x) :
    (translation a y).2 = (translation a x).2 := by
  simp only [translation,second,change]
  have t := p.carries h
  congr 1
  · exact p.1.symm
  rw [t]

def exponent (a : D.Label) (l : ℤ) (x y d : D.Label) :=
  integer d.2 ^ 2 + gamma a (l+1) y - gamma a l x

theorem Permitted.square (p : Permitted a l x y d) (h : Regular a l x) :
    exponent a l x y d = (integer d.2 - integer (translation a x).2)^2 := by
  unfold exponent gamma
  rw [p.keeps h,first_difference,first_difference,p.carries h,← p.1,p.2.1]
  ring

theorem Permitted.nonnegative (p : Permitted a l x y d) (h : Regular a l x) :
    0 ≤ exponent a l x y d := by
  rw [p.square h]
  exact sq_nonneg _

theorem Permitted.survives (p : Permitted a l x y d) (h : Regular a l x) :
    exponent a l x y d = 0 ↔ y = x ∧ d = translation a x := by
  rw [p.square h]
  constructor
  · intro zero
    have secondEq := sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
    have highEq : integer (encode a (l+1) y).1 = integer (encode a (l+1) x).1 := by
      linarith only [p.2.1,h.correct.2.1,secondEq]
    have e : y = x :=
      (shuffle a (l+1)).injective (Prod.ext (eq highEq) p.1.symm)
    rw [e] at p
    exact ⟨e,p.2.unique h.correct.2⟩
  rintro ⟨rfl,rfl⟩
  simp

end AtgCheck.Route.Radix
