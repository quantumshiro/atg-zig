import AtgCheck.ZigCommand

/-! Compiler token traces. The Zig front end supplies exact lexemes
and one delimiter pair per AST node. Thus nested calls, operands,
parentheses and control scopes are part of the equality checked by
the Lean kernel. A '#' followed by a node tag opens a span. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

abbrev Tokens := List String

namespace Tokens

def node (tag : String) (items : Tokens) : Tokens := ("#" ++ tag) :: (items ++ ["#"])
def ident (s : String) : Tokens := node "identifier" [s]
def num (n : ℕ) : Tokens := node "number_literal" [toString n]
def field (a : Tokens) (s : String) := node "field_access" (a ++ [".",s])
def index (a i : Tokens) := node "array_access" (a ++ ["["] ++ i ++ ["]"])
def builtin (name : String) (args : Tokens) :=
  node "builtin_call_two" ([name,"("] ++ args ++ [")"])
def call (f : Tokens) (args : Tokens) := node "call" (f ++ ["("] ++ args ++ [")"])
def checked (f : Tokens) := node "try" ("try" :: f)
def binary (op : String × String) (x y : Tokens) :=
  node op.1 (x ++ [op.2] ++ y)
def fail (s : String) := node "return" ("return" :: node "error_value" ["error",".",s])
def comma (x y : Tokens) := x ++ [","] ++ y
def stdAlias := node "simple_var_decl" (["const","std","="] ++
  builtin "@import" (node "string_literal" ["\"std\""]))
def mathAlias := node "simple_var_decl" (["const","math","="] ++ field (ident "std") "math")

end Tokens

def Width.suffix : Width → String
  | .ptr => "size"
  | .w1 => "1"
  | .w7 => "7"
  | .w8 => "8"
  | .w16 => "16"
  | .w32 => "32"
  | .w64 => "64"
  | .w128 => "128"
  | .w256 => "256"

open Tokens

def Ty.tokens : Ty → Tokens
  | .u w => ident ("u" ++ w.suffix)
  | .i w => ident ("i" ++ w.suffix)
  | .boolean => ident "bool"
  | .void => ident "void"
  | .view => node "ptr_type_aligned" (["[","]","const"] ++ ident "usize")
  | .buffer => node "ptr_type_aligned" (["[","]"] ++ ident "usize")
  | .flags => node "ptr_type_aligned" (["[","]"] ++ ident "bool")
  | .allocator => field (field (ident "std") "mem") "Allocator"
  | .rational => ident "Rational"
  | .dyadic => ident "Dyadic"

def Cmp.tokens : Cmp → String × String
  | .eq => ("equal_equal","==")
  | .ne => ("bang_equal","!=")
  | .lt => ("less_than","<")
  | .le => ("less_or_equal","<=")
  | .gt => ("greater_than",">")
  | .ge => ("greater_or_equal",">=")

def Bin.tokens : Bin → String × String
  | .add => ("add","+")
  | .sub => ("sub","-")
  | .mul => ("mul","*")
  | .div => ("div","/")
  | .mod => ("mod","%")
  | .bitXor => ("bit_xor","^")
  | .bitAnd => ("bit_and","&")
  | .bitOr => ("bit_or","|")

def Checked.name : Checked → String
  | .add => "add"
  | .mul => "mul"

def Fault.name : Fault → String
  | .overflow => "Overflow"
  | .invalidDimension => "InvalidDimension"
  | .invalidIndex => "InvalidIndex"
  | .invalidShape => "InvalidShape"
  | .duplicateIndex => "DuplicateIndex"
  | .divisionByZero => "DivisionByZero"
  | .nonExactDivision => "NonExactDivision"
  | .notDyadic => "NotDyadic"
  | .outOfMemory => "OutOfMemory"

def Expr.tokens : {t : Ty} → Expr Γ t → Tokens
  | _, .var i => ident i.name
  | _, .lit n => num n
  | _, .int n => num n
  | _, .neg x => node "negation" ("-" :: x.tokens)
  | _, .boolean b => ident (if b then "true" else "false")
  | _, .len x => field x.tokens "len"
  | _, .capacity x => field x.tokens "len"
  | _, .index x i => Tokens.index x.tokens i.tokens
  | _, .slot x i => Tokens.index x.tokens i.tokens
  | _, .flag x i => Tokens.index x.tokens i.tokens
  | _, .slice x i j => node "slice" (x.tokens ++ ["["] ++ i.tokens ++ [".."] ++ j.tokens ++ ["]"])
  | _, .cmp op x y => binary op.tokens x.tokens y.tokens
  | _, .bin op x y => binary op.tokens x.tokens y.tokens
  | _, .checked op x y => Tokens.checked (call (field (ident "math") op.name)
      (comma (ident "usize") (comma x.tokens y.tokens)))
  | _, .trunc x => builtin "@truncate" x.tokens
  | _, .asType (w := w) x => builtin "@as" (comma (Ty.u w).tokens x.tokens)
  | _, .widen true x => builtin "@as" (comma (ident "u128") x.tokens)
  | _, .widen false x => x.tokens
  | _, .narrow x => binary ("orelse","orelse")
      (call (field (ident "math") "cast") (comma (ident "usize") x.tokens)) (fail "Overflow")
  | _, .divExact x y => builtin "@divExact" (comma x.tokens y.tokens)
  | _, .min x y => builtin "@min" (comma x.tokens y.tokens)
  | _, .parens x => node "grouped_expression" (["("] ++ x.tokens ++ [")"])
  | _, .not x => node "bool_not" ("!" :: x.tokens)
  | _, .and x y => binary ("bool_and","and") x.tokens y.tokens
  | _, .or x y => binary ("bool_or","or") x.tokens y.tokens
  | _, .ite c x y => node "if" (["if","("] ++ c.tokens ++ [")"] ++ x.tokens ++ ["else"] ++ y.tokens)
  | _, .indexFound x i => binary ("bang_equal","!=")
      (call (field (field (ident "std") "mem") "indexOfScalar")
        (comma (ident "usize") (comma x.tokens i.tokens))) (ident "null")
  | _, .contains x i => call (ident "contains") (comma x.tokens i.tokens)
  | _, .binomial n k => Tokens.checked (call (ident "binomial") (comma n.tokens k.tokens))
  | _, .gcd a b => call (ident "gcd") (comma a.tokens b.tokens)
  | _, .checkSet n x => Tokens.checked (call (ident "checkSet") (comma n.tokens x.tokens))

end AtgCheck.Zig
