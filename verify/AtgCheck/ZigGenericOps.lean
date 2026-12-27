import AtgCheck.ZigGeneric

/-! Typed primitive operations. Dispatch branches for f64 and Complex
are preserved as closed syntax. Reaching one is a failed computation
in the exact fragment, so a successful proof cannot assume a result
for an unsupported operation. -/
namespace AtgCheck.Zig.Family
variable {K L : Type} {Γ : Env} {a b c r : TypeTag} {w u : Width}

inductive Omitted : TypeTag → Type
  | floatInt : Omitted .data
  | complexInt : Omitted .data
  | complexEq : Omitted .boolean
  | floatTest : Omitted .boolean
  | complexTest : Omitted .boolean
  | floatBin (op : Arithmetic) : Omitted .data
  | complexBin (op : Arithmetic) : Omitted .data
  | floatNeg : Omitted .data
  | complexNeg : Omitted .data
  | floatDiv : Omitted .data

inductive Unary : TypeTag → TypeTag → Type
  | not : Unary .boolean .boolean
  | asI (visible : Bool) : Unary (.nat .w32) .integer
  | asWord : Unary (.nat .w32) (.nat .ptr)
  | negateI : Unary .integer .integer
  | residue : Unary .field (.nat .w32)
  | record : Unary .integer .field
  | primeInt : Unary .integer .field
  | checkedCast : Unary .integer .data
  | dyadic : Unary .integer .data
  | customInt : Unary .integer .data
  | checkedNeg : Unary .data .data
  | customNeg : Unary .data .data
  | conjugate : Unary .data .data

def Unary.eval (p : ℕ) (f : Frame K) :
    {a b : TypeTag} → Unary a b → Value K a → Result (Value K b)
  | _, _, .not, b => .ok (!b)
  | _, _, .asI _, n => signed p .w128 n
  | _, _, .asWord, n => check p .ptr n
  | _, _, .negateI, n => signed p .w128 (-n)
  | _, _, .residue, n => .ok n
  | _, _, .record, n => Scalar.toUnsigned p .w32 n
  | _, _, .primeInt, n => f.primeInt n
  | _, _, .checkedCast, n => f.checked n
  | _, _, .dyadic, n => f.init n 0
  | _, _, .customInt, n => f.supplied.fromInt n
  | _, _, .checkedNeg, x => f.checked (-f.project x)
  | _, _, .customNeg, x => f.supplied.neg x
  | _, _, .conjugate, x => f.supplied.conj x

inductive Binary : TypeTag → TypeTag → TypeTag → Type
  | nat {w : Width} (op : Bin) : Binary (.nat w) (.nat w) (.nat w)
  | cmp {w : Width} (op : Cmp) : Binary (.nat w) (.nat w) .boolean
  | int (op : Arithmetic) : Binary .integer .integer .integer
  | mod : Binary .integer .integer .integer
  | primePow : Binary .field (.nat .ptr) .field
  | primeMul : Binary .field .field .field
  | checked (op : Arithmetic) : Binary .data .data .data
  | custom (op : Arithmetic) : Binary .data .data .data
  | builtinEq (op : Cmp) : Binary .data .data .boolean
  | customEq : Binary .data .data .boolean
  | eql : Binary .data .data .boolean
  | rem : Binary .data .data .data
  | divTrunc : Binary .data .data .data
  | customDiv : Binary .data .data .data
  | mul : Binary .data .data .data

def Binary.eval (p : ℕ) (f : Frame K) :
    {a b c : TypeTag} → Binary a b c → Value K a → Value K b → Result (Value K c)
  | _, _, _, .nat (w := w) op, x, y => op.eval p w x y
  | _, _, _, .cmp op, x, y => .ok (op.eval x y)
  | _, _, _, .int op, x, y => signed p .w128 (op.eval x y)
  | _, _, _, .mod, x, y => Scalar.Integer.mod.eval p .w128 x y
  | _, _, _, .primePow, a, e => f.primePow a e
  | _, _, _, .primeMul, a, b => f.primeMul a b
  | _, _, _, .checked op, a, b => f.checked (op.eval (f.project a) (f.project b))
  | _, _, _, .custom op, a, b => op.call f.supplied a b
  | _, _, _, .builtinEq op, a, b => .ok (op.eval (f.project a) (f.project b))
  | _, _, _, .customEq, a, b => f.supplied.eql a b
  | _, _, _, .eql, a, b => f.eql a b
  | _, _, _, .rem, a, b =>
    if f.project b = 0 then .error (.trap .divisionByZero)
    else f.checked ((f.project a).tmod (f.project b)) (.trap .overflow)
  | _, _, _, .divTrunc, a, b =>
    if f.project b = 0 then .error (.trap .divisionByZero)
    else f.checked ((f.project a).tdiv (f.project b)) (.trap .overflow)
  | _, _, _, .customDiv, a, b => f.supplied.div a b
  | _, _, _, .mul, a, b => f.mul a b

inductive Term (Γ : Env) : TypeTag → Type
  | get {a : TypeTag} (i : Slot Γ a) : Term Γ a
  | nat {w : Width} (n : ℕ) : Term Γ (.nat w)
  | bool (b : Bool) : Term Γ .boolean
  | zero : Term Γ .data
  | one : Term Γ .data
  | numZero : Term Γ .data
  | minusOne : Term Γ .data
  | minInt : Term Γ .data
  | modulus : Term Γ (.nat .w32)
  | flag (x : Flag) : Term Γ .boolean
  | unary {a b : TypeTag} (op : Unary a b) (x : Term Γ a) : Term Γ b
  | binary {a b c : TypeTag} (op : Binary a b c) (x : Term Γ a) (y : Term Γ b) : Term Γ c
  | and (x y : Term Γ .boolean) : Term Γ .boolean
  | or (x y : Term Γ .boolean) : Term Γ .boolean
  | omitted {a : TypeTag} (x : Omitted a) : Term Γ a

def Term.eval (p : ℕ) (f : Frame K) (s : Stack K Γ) :
    {a : TypeTag} → Term Γ a → Result (Value K a)
  | _, .get i => .ok (i.get s)
  | _, .nat (w := w) n => check p w n
  | _, .bool b => .ok b
  | _, .zero => .ok f.zero
  | _, .one => .ok f.one
  | _, .numZero => .ok (f.embed 0)
  | _, .minusOne => .ok (f.embed (-1))
  | _, .minInt => .ok (f.embed f.min)
  | _, .modulus => .ok f.modulus
  | _, .flag x => .ok (x.eval f.profile)
  | _, .unary op x => do op.eval p f (← x.eval p f s)
  | _, .binary op x y => do op.eval p f (← x.eval p f s) (← y.eval p f s)
  | _, .and x y => do if ← x.eval p f s then y.eval p f s else return false
  | _, .or x y => do if ← x.eval p f s then return true else y.eval p f s
  | _, .omitted _ => .error (.trap .badControl)

end AtgCheck.Zig.Family
