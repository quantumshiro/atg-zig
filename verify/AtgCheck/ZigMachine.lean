import Mathlib.Data.Nat.Basic

/-! A source-level Zig machine for finite arithmetic and slice kernels.
A word width is in bits. The abstract states range over all values
of the chosen width. Distinguish checked errors from safety traps and
from running out of the iteration budget in the executable evaluator. -/
namespace AtgCheck.Zig

inductive Width
  | ptr | w1 | w7 | w8 | w16 | w32 | w64 | w128 | w256
  deriving DecidableEq, Repr

def Width.bits (p : ℕ) : Width → ℕ
  | .ptr => p
  | .w1 => 1
  | .w7 => 7
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64
  | .w128 => 128
  | .w256 => 256

def Width.limit (p : ℕ) (w : Width) := 2 ^ w.bits p

inductive Ty
  | u (w : Width)
  | i (w : Width)
  | boolean
  | void
  | view
  | buffer
  | flags
  | allocator
  | rational
  | dyadic
  deriving DecidableEq, Repr

abbrev Ty.word := Ty.u .ptr

/-- Writable slices contain a slot for every allocated element. A missing
element denotes a live slot whose value has not been initialized. -/
abbrev Buffer (α : Type) := List (Option α)

@[reducible] def Val : Ty → Type
  | .u _ => ℕ
  | .i _ => ℤ
  | .boolean => Bool
  | .void => Unit
  | .view => List ℕ
  | .buffer => Buffer ℕ
  | .flags => Buffer Bool
  | .allocator => Bool
  | .rational => ℤ × ℤ
  | .dyadic => ℤ × ℤ

def Fits (p : ℕ) (n : ℕ) : Prop := n < 2 ^ p
def SignedFits (p : ℕ) (x : ℤ) : Prop :=
  -(2 ^ (p-1) : ℤ) ≤ x ∧ x < (2 ^ (p-1) : ℤ)

def Valid (p : ℕ) : (t : Ty) → Val t → Prop
  | .u w, v => Fits (w.bits p) v
  | .i w, v => SignedFits (w.bits p) v
  | .boolean, _ => True
  | .void, _ => True
  | .allocator, _ => True
  | .view, v => Fits p v.length ∧ ∀ n ∈ v, Fits p n
  | .buffer, v => Fits p v.length ∧ ∀ n, some n ∈ v → Fits p n
  | .flags, v => Fits p v.length
  | .rational, x => SignedFits 128 x.1 ∧ SignedFits 128 x.2
  | .dyadic, x => SignedFits 128 x.1 ∧ SignedFits 32 x.2

abbrev Ctx := List (String × Ty)

@[reducible] def Store : Ctx → Type
  | [] => Unit
  | (_, t) :: Γ => Val t × Store Γ

inductive Ref : Ctx → Ty → Type
  | here {x t Γ} : Ref ((x,t)::Γ) t
  | next {x t u Γ} : Ref Γ t → Ref ((x,u)::Γ) t

variable {Γ : Ctx} {t r : Ty} {w : Width}

def Ref.name : {Γ : Ctx} → Ref Γ t → String
  | (x,_)::_, .here => x
  | _, .next i => i.name

def Ref.read : {Γ : Ctx} → Ref Γ t → Store Γ → Val t
  | _, .here, σ => σ.1
  | _, .next i, σ => i.read σ.2

def Ref.set : {Γ : Ctx} → Ref Γ t → Store Γ → Val t → Store Γ
  | _, .here, σ, x => (x,σ.2)
  | _, .next i, σ, x => (σ.1,i.set σ.2 x)

theorem Ref.read_set (i : Ref Γ t) (σ : Store Γ) (v : Val t) :
    i.read (i.set σ v) = v := by
  induction i with
  | here => rfl
  | next i ih => exact ih σ.2 v

inductive Fault
  | overflow | invalidDimension | invalidIndex | invalidShape | duplicateIndex
  | divisionByZero | nonExactDivision | notDyadic | outOfMemory
  deriving DecidableEq, Repr

inductive Trap
  | overflow | divisionByZero | nonExactDivision | outOfBounds
  | lengthMismatch | uninitialized | missingReturn | badControl
  deriving DecidableEq, Repr

inductive Stop
  | err (e : Fault)
  | trap (t : Trap)
  | timeout
  deriving DecidableEq, Repr

abbrev Result := Except Stop

/-- A plain overflowing operation traps in the checked semantics.
The corresponding std.math operation returns error.Overflow. -/
def check (p : ℕ) (w : Width) (n : ℕ)
    (onOverflow : Stop := .trap .overflow) : Result ℕ :=
  if n < w.limit p then .ok n else .error onOverflow

def signed (p : ℕ) (w : Width) (x : ℤ)
    (onOverflow : Stop := .trap .overflow) : Result ℤ :=
  let h := (2 : ℤ) ^ (w.bits p - 1)
  if -h ≤ x ∧ x < h then .ok x else .error onOverflow

def get {α : Type} (xs : List α) (i : ℕ) : Result α :=
  match xs[i]? with
  | none => .error (.trap .outOfBounds)
  | some x => .ok x

def load {α : Type} (xs : Buffer α) (i : ℕ) : Result α := do
  match ← get xs i with
  | none => .error (.trap .uninitialized)
  | some x => .ok x

def write {α : Type} (xs : Buffer α) (i : ℕ) (x : α) : Result (Buffer α) :=
  if i < xs.length then .ok (xs.set i (some x))
  else .error (.trap .outOfBounds)

end AtgCheck.Zig
