import AtgCheck.ZigScalarEval

/-! Projection of scalar terms to the compiler's lexical traces.
Explicit casts retain the target type. Peer and argument promotions
have no tokens and are checked separately. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}
open Tokens

def Kind.tokens : Kind → Tokens
  | .value t => t.tokens
  | .ordering => field (ident "math") "Order"
  | .optional => node "optional_type" ("?" :: ident "i64")
  | .count _ => []

def callOne (g : Tokens) (args : Tokens) : Tokens :=
  node "call_one" (g ++ ["("] ++ args ++ [")"])

def Cast.tokens (target : Ty) (x : Tokens) : Cast → Tokens
  | .asTy => builtin "@as" (comma target.tokens x)
  | .implicit => x
  | .intCast => builtin "@intCast" x
  | .checked => binary ("orelse","orelse")
    (call (field (ident "math") "cast") (comma target.tokens x)) (fail "Overflow")

def Unary.tokens (x : Tokens) : {a b : Kind} → Unary a b → Tokens
  | _, _, .num => field x "num"
  | _, _, .den => field x "den"
  | _, _, .mantissa => field x "m"
  | _, _, .exponent => field x "exp"
  | _, _, .neg => node "negation" ("-" :: x)
  | _, _, .negate => checked (callOne (field (ident "math") "negate") x)
  | _, _, .abs => builtin "@abs" x
  | _, _, .ctz => builtin "@ctz" x
  | _, _, .clz => builtin "@clz" x
  | _, _, .castI (v := v) m => m.tokens (.i v) x
  | _, _, .castU (v := v) m => m.tokens (.u v) x
  | _, _, .toI (v := v) m => m.tokens (.i v) x
  | _, _, .toU (v := v) m => m.tokens (.u v) x
  | _, _, .countU (v := v) m => m.tokens (.u v) x
  | _, _, .countI (v := v) m => m.tokens (.i v) x
  | _, _, .boolI (w := w) => builtin "@as" (comma (Ty.i w).tokens (builtin "@intFromBool" x))
  | _, _, .some => x
  | _, _, .defaultZero => binary ("orelse","orelse") x (Tokens.num 0)
  | _, _, .rationalInt => callOne (field (ident "Rational") "int") x
  | _, _, .dyNeg => checked (callOne (field x "neg") [])
  | _, _, .bits => callOne (field x "denominatorBits") []
  | _, _, .ceiling => callOne (field x "logAbsCeil") []

def Integer.tokens (x y : Tokens) : Integer → Tokens
  | .add => binary Bin.add.tokens x y
  | .sub => binary Bin.sub.tokens x y
  | .mul => binary Bin.mul.tokens x y
  | .divTrunc => builtin "@divTrunc" (comma x y)
  | .divFloor => builtin "@divFloor" (comma x y)
  | .mod => builtin "@mod" (comma x y)
  | .rem => builtin "@rem" (comma x y)
  | .bitAnd => binary Bin.bitAnd.tokens x y
  | .min => builtin "@min" (comma x y)
  | .max => builtin "@max" (comma x y)

def record (a b : String) (x y : Tokens) (trailingComma : Bool) : Tokens :=
  let tag := if trailingComma then "struct_init_dot_two_comma" else "struct_init_dot_two"
  node tag ([".","{",".",a,"="] ++ x ++ [",",".",b,"="] ++ y ++
    (if trailingComma then [",","}"] else ["}"]))

def Binary.tokens (x y : Tokens) : {a b c : Kind} → Binary a b c → Tokens
  | _, _, _, .int op => op.tokens x y
  | _, _, _, .nat op => binary op.tokens x y
  | _, _, _, .cmpI op => binary op.tokens x y
  | _, _, _, .cmpU op => binary op.tokens x y
  | _, _, _, .order => call (field (ident "math") "order") (comma x y)
  | _, _, _, .shl => binary ("shl","<<") x y
  | _, _, _, .shr => binary ("shr",">>") x y
  | _, _, _, .fraction t => record "num" "den" x y t
  | _, _, _, .dyadic t => record "m" "exp" x y t
  | _, _, _, .gcd => call (ident "gcd") (comma x y)
  | _, _, _, .normalized => call (ident "normalized") (comma x y)
  | _, _, _, .normalize q =>
    call (if q then field (ident "Dyadic") "normalize" else ident "normalize") (comma x y)
  | _, _, _, .init => call (field (ident "Dyadic") "init") (comma x y)
  | _, _, _, .combine minus =>
    call (ident "combine") (comma x (comma y (ident (if minus then "true" else "false"))))

def Term.tokens : {a : Kind} → Term Γ a → Tokens
  | _, .read i => ident i.name
  | _, .lit n | _, .nat n => num n
  | _, .bool b => ident (if b then "true" else "false")
  | _, .null => ident "null"
  | _, .qZero | _, .dZero => ident "zero"
  | _, .unary op x => op.tokens x.tokens
  | _, .binary op x y => op.tokens x.tokens y.tokens
  | _, .parens x => node "grouped_expression" (["("] ++ x.tokens ++ [")"])
  | _, .and x y => Tokens.binary ("bool_and","and") x.tokens y.tokens
  | _, .or x y => Tokens.binary ("bool_or","or") x.tokens y.tokens
  | _, .ite c x y =>
    node "if" (["if","("] ++ c.tokens ++ [")"] ++ x.tokens ++ ["else"] ++ y.tokens)

end AtgCheck.Zig.Scalar
