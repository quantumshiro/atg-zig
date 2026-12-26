import AtgCheck.ZigScalarTokens

/-! Source-level syntax for scalar methods, their record fields,
error set and distinguished constants. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}
open Tokens

def Integer.update : Integer → String × String
  | .add => Tokens.update .add
  | .sub => Tokens.update .sub
  | .mul => Tokens.update .mul
  | _ => ("unsupported","")

def Code.items : {Γ : Ctx} → Code r Γ → Items
  | _, .done => []
  | _, .ret x => [(node "return" ("return" :: x.tokens),true)]
  | _, .err e => [(fail e.name,true)]
  | _, .decl (t := t) n m annot x k =>
    (Tokens.decl n m (if annot then t.tokens else []) x.tokens,true)::k.items
  | _, .updateI i op x k =>
    (Tokens.binary op.update (ident i.name) x.tokens,true)::k.items
  | _, .updateU i op x k =>
    (Tokens.binary (Tokens.update op) (ident i.name) x.tokens,true)::k.items
  | _, .guard c body k =>
    let xs := body.items
    let semi := match xs with | [(_,true)] => true | _ => false
    (node "if_simple" (["if","("] ++ c.tokens ++ [")"] ++ stand xs),semi)::k.items
  | _, .loop c inc body k =>
    let xs := inc.items
    let tag := if xs.isEmpty then "while_simple" else "while_cont"
    let post := if xs.isEmpty then [] else [":","("] ++ stand xs ++ [")"]
    (node tag (["while","("] ++ c.tokens ++ [")"] ++ post ++ block body.items),false)::k.items

def Method.tokens (m : Method Γ r) : Tokens :=
  let out := if m.fallible then binary ("error_union","!") (ident "Error") r.tokens
    else r.tokens
  let tag := if Γ.length ≤ 1 then "fn_proto_simple" else "fn_proto_multi"
  let vis := if m.visible then ["pub"] else []
  node "fn_decl" (node tag (vis ++ ["fn",m.name,"("] ++ params Γ ++ [")"] ++ out)
    ++ block m.body.items)

def errors := node "simple_var_decl" (["pub","const","Error","="] ++
  node "error_set_decl" ["error","{","Overflow",",","DivisionByZero",",",
    "NonExactDivision",",","NonFinite",",","NotDyadic","}"])

def ratConstant (name : String) (x : ℕ) := node "simple_var_decl"
  (["pub","const",name,"="] ++ callOne (ident "int") (num x))

def dyadConstant (name : String) (x : ℕ) := node "simple_var_decl"
  (["pub","const",name,":"] ++ ident "Dyadic" ++ ["="] ++ record "m" "exp" (num x) (num 0) false)

def member (name : String) (t : Ty) := node "container_field_init" ([name,":"] ++ t.tokens)

def rationalFields := [member "num" (.i .w128),member "den" (.i .w128)]
def dyadicFields := [member "m" (.i .w128),member "exp" (.i .w32)]

end AtgCheck.Zig.Scalar
