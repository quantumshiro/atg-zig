import AtgCheck.ZigGenericEval
import AtgCheck.ZigScalarAlignment

/-! Compiler syntax of the generic exact operators. The skipped
floating-point branches are fixed syntax trees. No token list is
accepted as an executable operand. -/
namespace AtgCheck.Zig.Family
variable {K L : Type} {Γ : Env} {a b c r : TypeTag} {w u : Width}
open Tokens

abbrev Factory := Tokens × List Tokens × List Tokens

namespace Syntax

def direct (name : String) (args : Tokens) := Scalar.callOne (ident name) args
def invoke (x : Tokens) (name : String) (args : Tokens) := Scalar.callOne (field x name) args
def enumLit (name : String) := node "enum_literal" [".",name]
def stringLit (s : String) := node "string_literal" ["\"" ++ s ++ "\""]
def equal (x y : Tokens) := binary Cmp.eq.tokens x y
def not (x : Tokens) := node "bool_not" ("!"::x)
def negate (x : Tokens) := node "negation" ("-"::x)
def boolAnd (x y : Tokens) := binary ("bool_and","and") x y
def boolOr (x y : Tokens) := binary ("bool_or","or") x y
def group (x : Tokens) := node "grouped_expression" (["("] ++ x ++ [")"])
def finiteTest (x : Tokens) := not (invoke (ident "math") "isFinite" x)
def checkedValue (x : Tokens) := direct "check" x
def typeInfo := builtin "@typeInfo" (ident "K")
def factory (n param type : String) :=
  node "fn_proto_simple" (["pub","fn",n,"(","comptime",param,":"] ++ ident type ++ [")"] ++ ident "type")
def publicConst (name : String) (type x : Tokens) :=
  node "simple_var_decl" (["pub","const",name] ++
    (if type.isEmpty then [] else ":" :: type) ++ ["="] ++ x)
def alt (cond x y : Tokens) := node "if" (["if","("] ++ cond ++ [")"] ++ x ++ ["else"] ++ y)
def when (cond body : Tokens) := node "if_simple" (["if","("] ++ cond ++ [")"] ++ body)
def ret (x : Tokens) := node "return" ("return"::x)
def math (name : String) := field (ident "math") name

end Syntax
open Syntax

def TypeTag.tokens : TypeTag → Tokens
  | .boolean => ident "bool"
  | .nat w => (Ty.u w).tokens
  | .integer => ident "i128"
  | .data => ident "K"
  | .field => ident "F"

def Arithmetic.op : Arithmetic → Bin
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def Arithmetic.name (op : Arithmetic) := op.op.tokens.1

def Flag.tokens : Flag → Tokens
  | .integer => ident "integer"
  | .float => ident "float"
  | .complex => ident "complex"
  | .signed => equal (field (field typeInfo "int") "signedness") (enumLit "signed")
  | .dyadic => equal (ident "K") (ident "Dyadic")
  | .hasConjugate => builtin "@hasDecl" (comma (ident "K") (stringLit "conjugate"))

def Omitted.tokens : {a : TypeTag} → Omitted a → Tokens
  | _, .floatInt => builtin "@floatFromInt" (ident "x")
  | _, .complexInt =>
    call (enumLit "init") (comma (builtin "@floatFromInt" (ident "x")) (num 0))
  | _, .complexEq => boolAnd
    (equal (field (ident "a") "re") (field (ident "b") "re"))
    (equal (field (ident "a") "im") (field (ident "b") "im"))
  | _, .floatTest => finiteTest (ident "x")
  | _, .complexTest => group (boolOr (finiteTest (field (ident "x") "re"))
      (finiteTest (field (ident "x") "im")))
  | _, .floatBin op => checkedValue (binary op.op.tokens (ident "a") (ident "b"))
  | _, .complexBin op => checkedValue (invoke (ident "a") op.name (ident "b"))
  | _, .floatNeg => checkedValue (negate (ident "a"))
  | _, .complexNeg => checkedValue (invoke (ident "a") "neg" [])
  | _, .floatDiv => checkedValue (binary Bin.div.tokens (ident "a") (ident "b"))

def Unary.tokens (x : Tokens) : {a b : TypeTag} → Unary a b → Tokens
  | _, _, .not => Syntax.not x
  | _, _, .asI true => builtin "@as" (comma (ident "i128") x)
  | _, _, .asI false | _, _, .asWord => x
  | _, _, .negateI => negate x
  | _, _, .residue => field x "v"
  | _, _, .record => node "struct_init_dot_two" ([".","{",".","v","="] ++
      builtin "@intCast" x ++ ["}"])
  | _, _, .primeInt => direct "int" x
  | _, _, .checkedCast => binary ("orelse","orelse") (call (math "cast") (comma (ident "K") x))
      (node "error_value" ["error",".","Overflow"])
  | _, _, .dyadic => call (field (ident "Dyadic") "init") (comma x (num 0))
  | _, _, .customInt => invoke (ident "K") "int" x
  | _, _, .checkedNeg => invoke (ident "math") "negate" x
  | _, _, .customNeg => invoke x "neg" []
  | _, _, .conjugate => invoke x "conjugate" []

def Binary.tokens (x y : Tokens) : {a b c : TypeTag} → Binary a b c → Tokens
  | _, _, _, .nat op => binary op.tokens x y
  | _, _, _, .cmp op | _, _, _, .builtinEq op => binary op.tokens x y
  | _, _, _, .int op => binary op.op.tokens x y
  | _, _, _, .mod => builtin "@mod" (comma x y)
  | _, _, _, .primePow => Tokens.checked (call (field (direct "Ops" (ident "F")) "pow") (comma x y))
  | _, _, _, .primeMul => invoke x "mul" y
  | _, _, _, .checked op => call (math op.name) (comma (ident "K") (comma x y))
  | _, _, _, .custom op => invoke x op.name y
  | _, _, _, .customEq => invoke x "eql" y
  | _, _, _, .eql => call (ident "eql") (comma x y)
  | _, _, _, .rem => builtin "@rem" (comma x y)
  | _, _, _, .divTrunc => builtin "@divTrunc" (comma x y)
  | _, _, _, .customDiv => invoke x "div" y
  | _, _, _, .mul => Tokens.checked (call (ident "mul") (comma x y))

def Term.tokens : {a : TypeTag} → Term Γ a → Tokens
  | _, .get i => ident i.name
  | _, .nat n => num n
  | _, .bool b => ident (if b then "true" else "false")
  | _, .zero => ident "zero"
  | _, .one => ident "one"
  | _, .numZero => num 0
  | _, .minusOne => negate (num 1)
  | _, .minInt => invoke (ident "math") "minInt" (ident "K")
  | _, .modulus => ident "modulus"
  | _, .flag x => x.tokens
  | _, .unary op x => op.tokens x.tokens
  | _, .binary op x y => op.tokens x.tokens y.tokens
  | _, .and x y => boolAnd x.tokens y.tokens
  | _, .or x y => boolOr x.tokens y.tokens
  | _, .omitted x => x.tokens

end AtgCheck.Zig.Family
