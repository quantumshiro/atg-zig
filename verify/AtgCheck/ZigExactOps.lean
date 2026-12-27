import AtgCheck.ZigGenericPowerLoop
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Field.Defs

/-! Relational interface for exact matrix and tensor arithmetic.
The source evaluator works on stored values. A representation
relates each valid value to its mathematical interpretation. Failure
is allowed only in the designated class, such as checked overflow. -/
namespace AtgCheck.Zig.Family
variable {K L R S : Type}

def Never (_ : Stop) : Prop := False
def Overflow (e : Stop) : Prop := e = .err .overflow
def DivisionError (allowed : Stop → Prop) (e : Stop) : Prop :=
  allowed e ∨ e = .err .nonExactDivision

def Good (allowed : Stop → Prop) (rep : K → R → Prop) (out : Result K) (target : R) : Prop :=
  match out with
  | .ok x => rep x target
  | .error e => allowed e

namespace Good
variable {allowed : Stop → Prop} {rep : K → R → Prop} {rep' : L → S → Prop}
  {out : Result K} {x : K} {e : Stop} {a : R} {b : S}

theorem success (h : Good allowed rep out a) (ho : out = .ok x) : rep x a := by
  subst out
  exact h

theorem failure (h : Good allowed rep out a) (ho : out = .error e) : allowed e := by
  subst out
  exact h

theorem total (h : Good Never rep out a) : ∃ x, out = .ok x ∧ rep x a := by
  cases out with
  | ok x => exact ⟨x,rfl,h⟩
  | error => exact False.elim h

theorem weaken {larger : Stop → Prop} (h : Good allowed rep out a)
    (incl : ∀ e, allowed e → larger e) : Good larger rep out a := by
  cases out with
  | ok => exact h
  | error e => exact incl e h

theorem bind {f : K → Result L} (h : Good allowed rep out a)
    (k : ∀ x, rep x a → Good allowed rep' (f x) b) :
    Good allowed rep' (out >>= f) b := by
  cases out with
  | ok x => exact k x h
  | error => exact h

end Good

def Multiplies [Mul R] (allowed : Stop → Prop) (rep : K → R → Prop)
    (mul : K → K → Result K) : Prop :=
  ∀ {x y : K} {a b : R}, rep x a → rep y b → Good allowed rep (mul x y) (a*b)

structure ExactOps [Ring R] (p : ℕ) (allowed : Stop → Prop) (rep : K → R → Prop) (ops : API K) : Prop where
  zero : rep ops.zero 0
  one : rep ops.one 1
  check : ∀ x a, rep x a → ops.check x = .ok x
  fromInt : ∀ n : ℤ, SignedFits 128 n → Good allowed rep (ops.fromInt n) n
  eql : ∀ {x y : K} {a b : R}, rep x a → rep y b →
    ∃ v : Bool, ops.eql x y = .ok v ∧ (v = true ↔ a = b)
  add : ∀ {x y : K} {a b : R}, rep x a → rep y b → Good allowed rep (ops.add x y) (a+b)
  sub : ∀ {x y : K} {a b : R}, rep x a → rep y b → Good allowed rep (ops.sub x y) (a-b)
  neg : ∀ {x : K} {a : R}, rep x a → Good allowed rep (ops.neg x) (-a)
  mul : Multiplies allowed rep ops.mul
  conj : ∀ {x : K} {a : R}, rep x a → ops.conj x = .ok x
  pow : ∀ {x : K} {a : R} {n : ℕ}, Fits p n → rep x a → Good allowed rep (ops.pow x n) (a^n)

def ExactDivision [Field R] (allowed : Stop → Prop) (rep : K → R → Prop)
    (ops : API K) : Prop :=
  ∀ {x y : K} {a b : R}, rep x a → rep y b →
    (b = 0 → ops.div x y = .error (.err .divisionByZero)) ∧
    (b ≠ 0 → Good allowed rep (ops.div x y) (a/b))

end AtgCheck.Zig.Family
