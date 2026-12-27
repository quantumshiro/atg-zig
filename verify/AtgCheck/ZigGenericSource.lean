import AtgCheck.ZigGenericTokens

/-! Projection of generic methods and checks on invisible
promotions, width inference, local mutation and lexical scope. -/
namespace AtgCheck.Zig.Family
variable {K L : Type} {Γ : Env} {a b c r : TypeTag} {w u : Width}
open Tokens Syntax

private def scaledComplex (v : String) := call (field (ident "Complex") "init")
  (comma (binary Bin.div.tokens (field (ident v) "re") (ident "scale"))
    (binary Bin.div.tokens (field (ident v) "im") (ident "scale")))

private def complexDivision : Items :=
  [(decl "scale" false [] (builtin "@max"
      (comma (builtin "@abs" (field (ident "b") "re"))
        (builtin "@abs" (field (ident "b") "im")))),true),
   (decl "u" false [] (scaledComplex "b"),true),
   (decl "v" false [] (scaledComplex "a"),true),
   (ret (checkedValue (invoke (ident "v") "div" (ident "u"))),true)]

private def simple : Items → Bool
  | [(_,true)] => true
  | _ => false

def Code.items : {Γ : Env} → Code r Γ → Items
  | _, .done => []
  | _, .ret x => [(Syntax.ret x.tokens,true)]
  | _, .err e => [(fail e.name,true)]
  | _, .nonFinite => [(fail "NonFinite",true)]
  | _, .complexDiv => complexDivision
  | _, .decl (a := a) n ann x k =>
    (Tokens.decl n true (if ann then a.tokens else []) x.tokens,true)::k.items
  | _, .assign i x k => (Tokens.assign (ident i.name) x.tokens,true)::k.items
  | _, .add i x k => (binary (update .add) (ident i.name) x.tokens,true)::k.items
  | _, .halve i k => (binary ("assign_shr",">>=") (ident i.name) (num 1),true)::k.items
  | _, .guard c body k => (Syntax.when c.tokens (stand body.items),simple body.items)::k.items
  | _, .loop c inc body k =>
    let xs := inc.items
    let tag := if xs.isEmpty then "while_simple" else "while_cont"
    let post := if xs.isEmpty then [] else [":","("] ++ stand xs ++ [")"]
    (node tag (["while","("] ++ c.tokens ++ [")"] ++ post ++ stand body.items),
      simple body.items)::k.items

def params : Env → Tokens
  | [] => []
  | (n,t)::Γ => [n,":"] ++ t.tokens ++ (if Γ.isEmpty then [] else ","::params Γ)

def Method.tokens (m : Method Γ r) : Tokens :=
  let out := if m.fallible then binary ("error_union","!") (ident "Error") r.tokens
    else r.tokens
  let tag := if Γ.length ≤ 1 then "fn_proto_simple" else "fn_proto_multi"
  node "fn_decl" (node tag (["pub","fn",m.name,"("] ++ params Γ ++ [")"] ++ out)
    ++ block m.body.items)

def Unary.origin (fallible : Bool) (x : Origin) : {a b : TypeTag} → Unary a b → Origin
  | _, _, .asI false | _, _, .asWord => if x.known then .promote else .invalid
  | _, _, .checkedCast | _, _, .checkedNeg | _, _, .dyadic | _, _, .customNeg =>
    .required (fallible && x.known)
  | _, _, .record => if x.known then .context else .invalid
  | _, _, _ => .required x.known

def Binary.origin (fallible : Bool) (x y : Origin) : {a b c : TypeTag} → Binary a b c → Origin
  | _, _, _, .nat _ | _, _, _, .cmp _ | _, _, _, .int _ | _, _, _, .mod
  | _, _, _, .builtinEq _ | _, _, _, .rem | _, _, _, .divTrunc => .peer x y
  | _, _, _, .primePow => .required (fallible && x.known && Scalar.supplied y)
  | _, _, _, .primeMul | _, _, _, .checked _ | _, _, _, .custom _
  | _, _, _, .customDiv | _, _, _, .mul => .required (fallible && x.known && y.known)
  | _, _, _, .customEq | _, _, _, .eql => .required (x.known && y.known)

def Term.origin (fallible : Bool) : {a : TypeTag} → Term Γ a → Origin
  | _, .nat _ | _, .numZero | _, .minusOne => .context
  | _, .unary op x => op.origin fallible (x.origin fallible)
  | _, .binary op x y => op.origin fallible (x.origin fallible) (y.origin fallible)
  | _, .and x y | _, .or x y => .required ((x.origin fallible).known && (y.origin fallible).known)
  | _, _ => .fixed

def allowed (n : String) : Bool := !["std","math","K","F","Ops","Error","Dyadic","Complex",
    "one","zero","modulus","integer","float","complex","mul","eql","int","check"].contains n

def Code.coherent (fallible : Bool) : {Γ : Env} → List String → Code r Γ → Bool
  | _, _, .done => true
  | _, _, .ret x => (x.origin fallible).accepts
  | _, _, .err _ | _, _, .nonFinite | _, _, .complexDiv => fallible
  | Γ, m, .decl n annot v k =>
    allowed n && !(Γ.map Prod.fst).contains n &&
      (if annot then (v.origin fallible).accepts else (v.origin fallible).known) &&
      k.coherent fallible (n::m)
  | _, m, .assign i v k => m.contains i.name && (v.origin fallible).accepts && k.coherent fallible m
  | _, m, .add i v k => m.contains i.name && (v.origin fallible).accepts && k.coherent fallible m
  | _, m, .halve i k => m.contains i.name && k.coherent fallible m
  | _, m, .guard c b k =>
    (c.origin fallible).known && b.coherent fallible m && k.coherent fallible m
  | _, m, .loop c inc b k =>
    (c.origin fallible).known && inc.coherent fallible m && b.coherent fallible m &&
      k.coherent fallible m

def Method.coherent (m : Method Γ r) : Bool :=
  decide (Γ.map Prod.fst).Nodup && Γ.all (fun d => allowed d.1) && m.body.coherent m.fallible []

def Aligned (source : Tokens) (m : Method Γ r) (claim : Method Γ r → Prop) : Prop :=
  m.tokens = source ∧ m.coherent = true ∧ claim m

end AtgCheck.Zig.Family
