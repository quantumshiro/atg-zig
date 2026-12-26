import AtgCheck.ZigScalar

/-! Typed primitive operations of the exact fraction and dyadic
methods. The operation indices determine both input and output types.
Only the declared record fields and named callees are available. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}

inductive Unary : Kind → Kind → Type
  | num : Unary Q (I .w128)
  | den : Unary Q (I .w128)
  | mantissa : Unary D (I .w128)
  | exponent : Unary D (I .w32)
  | neg {w : Width} : Unary (I w) (I w)
  | negate {w : Width} : Unary (I w) (I w)
  | abs {w : Width} : Unary (I w) (U w)
  | ctz {w : Width} : Unary (I w) (.count w)
  | clz {w : Width} : Unary (U w) (.count w)
  | castI {u v : Width} (mode : Cast) : Unary (I u) (I v)
  | castU {u v : Width} (mode : Cast) : Unary (U u) (U v)
  | toI {u v : Width} (mode : Cast) : Unary (U u) (I v)
  | toU {u v : Width} (mode : Cast) : Unary (I u) (U v)
  | countU {u v : Width} (mode : Cast) : Unary (.count u) (U v)
  | countI {u v : Width} (mode : Cast) : Unary (.count u) (I v)
  | boolI {w : Width} : Unary B (I w)
  | some : Unary (I .w64) .optional
  | defaultZero : Unary .optional (I .w64)
  | rationalInt : Unary (I .w128) Q
  | dyNeg : Unary D D
  | bits : Unary D (U .w32)
  | ceiling : Unary D .optional

def Unary.eval (p : ℕ) (f : Links) : {a b : Kind} → Unary a b → Data a → Result (Data b)
  | _, _, .num, q => .ok q.1
  | _, _, .den, q => .ok q.2
  | _, _, .mantissa, d => .ok d.1
  | _, _, .exponent, d => .ok d.2
  | _, _, .neg (w := w), n => signed p w (-n)
  | _, _, .negate (w := w), n => signed p w (-n) (.err .overflow)
  | _, _, .abs, n => .ok n.natAbs
  | _, _, .ctz (w := w), n => .ok (trailing (w.bits p) n.natAbs)
  | _, _, .clz (w := w), n => .ok (leading (w.bits p) n)
  | _, _, .castI (v := v) mode, n => signed p v n mode.failure
  | _, _, .castU (v := v) mode, n => check p v n mode.failure
  | _, _, .toI (v := v) mode, n => signed p v (n : ℤ) mode.failure
  | _, _, .toU (v := v) mode, n => toUnsigned p v n mode.failure
  | _, _, .countU (v := v) mode, n => check p v n mode.failure
  | _, _, .countI (v := v) mode, n => signed p v (n : ℤ) mode.failure
  | _, _, .boolI (w := w), flag => signed p w (if flag then 1 else 0)
  | _, _, .some, n => .ok (Option.some n)
  | _, _, .defaultZero, n => .ok (n.getD 0)
  | _, _, .rationalInt, n => f.int n
  | _, _, .dyNeg, d => f.neg d
  | _, _, .bits, d => f.bits d
  | _, _, .ceiling, d => f.ceiling d

inductive Binary : Kind → Kind → Kind → Type
  | int {w : Width} (op : Integer) : Binary (I w) (I w) (I w)
  | nat {w : Width} (op : Bin) : Binary (U w) (U w) (U w)
  | cmpI {w : Width} (op : Cmp) : Binary (I w) (I w) B
  | cmpU {w : Width} (op : Cmp) : Binary (U w) (U w) B
  | order {w : Width} : Binary (I w) (I w) .ordering
  | shl {w : Width} : Binary (I w) (U (ShiftWidth w)) (I w)
  | shr {w : Width} : Binary (I w) (U (ShiftWidth w)) (I w)
  | fraction (comma : Bool) : Binary (I .w128) (I .w128) Q
  | dyadic (comma : Bool) : Binary (I .w128) (I .w32) D
  | gcd : Binary (U .w256) (U .w256) (U .w256)
  | normalized : Binary (I .w256) (I .w256) Q
  | normalize (qualified : Bool) : Binary (I .w256) (I .w64) D
  | init : Binary (I .w128) (I .w32) D
  | combine (minus : Bool) : Binary D D D

def Binary.eval (p : ℕ) (f : Links) :
    {a b c : Kind} → Binary a b c → Data a → Data b → Result (Data c)
  | _, _, _, .int (w := w) op, x, y => op.eval p w x y
  | _, _, _, .nat (w := w) op, x, y => op.eval p w x y
  | _, _, _, .cmpI op, x, y => .ok (op.eval x y)
  | _, _, _, .cmpU op, x, y => .ok (op.eval x y)
  | _, _, _, .order, x, y => .ok (compare x y)
  | _, _, _, .shl (w := w), x, k => leftShift (w.bits p) x k
  | _, _, _, .shr (w := w), x, k => rightShift (w.bits p) x k
  | _, _, _, .fraction _, x, y => .ok (x,y)
  | _, _, _, .dyadic _, x, y => .ok (x,y)
  | _, _, _, .gcd, x, y => f.gcd x y
  | _, _, _, .normalized, x, y => f.normalized x y
  | _, _, _, .normalize _, x, y => f.normalize x y
  | _, _, _, .init, x, y => f.init x y
  | _, _, _, .combine minus, x, y => f.combine x y minus

end AtgCheck.Zig.Scalar
