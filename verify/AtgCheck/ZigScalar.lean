import AtgCheck.ZigAlignment
import AtgCheck.ZigGcd

/-! The exact scalar fragment. Surface values reuse the checked
machine's signed integers, unsigned words and record representations.
An ordering and an optional exponent appear as return values only.
The result of a bit count remembers the width of its operand. -/
namespace AtgCheck.Zig.Scalar

abbrev Pair := ℤ × ℤ

inductive Kind
  | value (ty : Ty)
  | ordering
  | optional
  | count (operand : Width)
  deriving DecidableEq, Repr

abbrev I (w : Width) := Kind.value (.i w)
abbrev U (w : Width) := Kind.value (.u w)
abbrev B := Kind.value .boolean
abbrev Q := Kind.value .rational
abbrev D := Kind.value .dyadic

@[reducible] def Data : Kind → Type
  | .value ty => Val ty
  | .ordering => Ordering
  | .optional => Option ℤ
  | .count _ => ℕ

/-- Only the named lexical dependencies of the scalar methods.
The theorems below instantiate each with its own source interpreter.
A missing method cannot contribute a successful evaluation. -/
structure Links where
  gcd : ℕ → ℕ → Result ℕ := fun _ _ => .error (.trap .badControl)
  int : ℤ → Result Pair := fun _ => .error (.trap .badControl)
  normalized : ℤ → ℤ → Result Pair := fun _ _ => .error (.trap .badControl)
  normalize : ℤ → ℤ → Result Pair := fun _ _ => .error (.trap .badControl)
  init : ℤ → ℤ → Result Pair := fun _ _ => .error (.trap .badControl)
  neg : Pair → Result Pair := fun _ => .error (.trap .badControl)
  combine : Pair → Pair → Bool → Result Pair := fun _ _ _ => .error (.trap .badControl)
  bits : Pair → Result ℕ := fun _ => .error (.trap .badControl)
  ceiling : Pair → Result (Option ℤ) := fun _ => .error (.trap .badControl)

inductive Cast
  | asTy
  | implicit
  | intCast
  | checked
  deriving DecidableEq, Repr

def Cast.failure : Cast → Stop
  | .checked => .err .overflow
  | _ => .trap .overflow

def toUnsigned (p : ℕ) (w : Width) (x : ℤ) (e : Stop := .trap .overflow) : Result ℕ :=
  if x < 0 then .error e else check p w x.toNat e

/-- Two's-complement interpretation of a signed bitwise and. -/
def bitAnd (bits : ℕ) (x y : ℤ) : ℤ :=
  let m := 2^bits
  let a := (x % (m : ℕ)).toNat
  let b := (y % (m : ℕ)).toNat
  Int.bmod ((a &&& b : ℕ) : ℤ) m

def trailing (bits n : ℕ) : ℕ := Nat.findGreatest (fun t => 2^t ∣ n) bits
def leading (bits n : ℕ) : ℕ := if n = 0 then bits else bits - (n.log2+1)

/-- A non-exact left shift discards high bits. Right shift of a
signed value replicates the sign bit. Shift-count bounds are explicit. -/
def leftShift (bits : ℕ) (x : ℤ) (k : ℕ) : Result ℤ :=
  if k < bits then .ok (Int.bmod (x * (2:ℤ)^k) (2^bits)) else .error (.trap .overflow)

def rightShift (bits : ℕ) (x : ℤ) (k : ℕ) : Result ℤ :=
  if k < bits then .ok (x / (2:ℤ)^k) else .error (.trap .overflow)

def ShiftWidth : Width → Width
  | .w256 => .w8
  | .w128 => .w7
  | _ => .ptr

inductive Integer
  | add | sub | mul | divTrunc | divFloor | mod | rem | bitAnd | min | max
  deriving DecidableEq, Repr

def Integer.eval (p : ℕ) (w : Width) (op : Integer) (x y : ℤ) : Result ℤ :=
  match op with
  | .add => signed p w (x+y)
  | .sub => signed p w (x-y)
  | .mul => signed p w (x*y)
  | .divTrunc =>
    if y = 0 then .error (.trap .divisionByZero) else signed p w (x.tdiv y)
  | .divFloor =>
    if y = 0 then .error (.trap .divisionByZero) else signed p w (x.fdiv y)
  | .mod => if y ≤ 0 then .error (.trap .divisionByZero) else .ok (x % y)
  | .rem => if y = 0 then .error (.trap .divisionByZero) else .ok (x.tmod y)
  | .bitAnd => .ok (Scalar.bitAnd (w.bits p) x y)
  | .min => .ok (Min.min x y)
  | .max => .ok (Max.max x y)

end AtgCheck.Zig.Scalar
