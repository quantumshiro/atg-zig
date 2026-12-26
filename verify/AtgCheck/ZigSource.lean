import AtgCheck.ZigTokens

/-! Syntax projection of commands and complete functions. Spans and
semicolon positions match the compiler's parser. No free-form Zig
statement or Lean callback can appear inside a command. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Tokens
abbrev Items := List (Tokens × Bool)

def block (xs : Items) : Tokens :=
  let small := xs.length ≤ 2
  let semi := (xs.getLast?.map Prod.snd).getD false
  let tag := if small then (if semi then "block_two_semicolon" else "block_two")
    else (if semi then "block_semicolon" else "block")
  node tag (["{"] ++ xs.flatMap (fun i => i.1 ++ if i.2 then [";"] else []) ++ ["}"])

def stand : Items → Tokens
  | [(x,true)] => x
  | xs => block xs

def decl (name : String) (mutable : Bool) (ty x : Tokens) : Tokens :=
  node "simple_var_decl" ([if mutable then "var" else "const",name] ++
    (if ty.isEmpty then [] else ":" :: ty) ++ ["="] ++ x)

def assign (x y : Tokens) : Tokens := binary ("assign","=") x y
def update (op : Bin) := ("assign_" ++ op.tokens.1,op.tokens.2 ++ "=")

def each (tag : String) (args names : Tokens) (body : Items) : Tokens :=
  node tag (["for","("] ++ args ++ [")","|"] ++ names ++ ["|"] ++ block body)

def alloc (a name : String) (ty n x : Tokens) : Items :=
  [(decl name false [] (checked (call (field (ident a) "alloc") (comma ty n))),true),
   (node "errdefer" ("errdefer" :: node "call_one"
    (field (ident a) "free" ++ ["("] ++ ident name ++ [")"])),true),
   (builtin "@memset" (comma (ident name) x),true)]

def params : Ctx → Tokens
  | [] => []
  | (x,t)::Γ => [x,":"] ++ t.tokens ++ (if Γ.isEmpty then [] else "," :: params Γ)

end Tokens

open Tokens

def Cmd.items : {Γ : Ctx} → Cmd r Γ → Items
  | _, .done => []
  | _, .ret x => [(node "return" ("return" :: x.tokens),true)]
  | _, .err e => [(fail e.name,true)]
  | _, .leave => [(node "break" ["break"],true)]
  | _, .again => [(node "continue" ["continue"],true)]
  | _, .decl (t := t) a m h x k =>
    (Tokens.decl a m (if h then t.tokens else []) x.tokens,true)::k.items
  | _, .assign i x k => (Tokens.assign (ident i.name) x.tokens,true)::k.items
  | _, .update i op x k =>
    (binary (Tokens.update op) (ident i.name) x.tokens,true)::k.items
  | _, .put a i x k =>
    (Tokens.assign (index (ident a.name) i.tokens) x.tokens,true)::k.items
  | _, .mark a i x k =>
    (Tokens.assign (index (ident a.name) i.tokens) x.tokens,true)::k.items
  | _, .invoke x k => (x.tokens,true)::k.items
  | _, .guard c body k =>
    (node "if_simple" (["if","("] ++ c.tokens ++ [")"] ++ stand body.items),true)::k.items
  | _, .each xs a body k =>
    (Tokens.each "for_simple" xs.tokens [a] body.items,false)::k.items
  | _, .zip xs ys a b body k =>
    (Tokens.each "for" (comma xs.tokens ys.tokens) [a,",",b] body.items,false)::k.items
  | _, .indexed xs a b body k =>
    (Tokens.each "for" (comma xs.tokens (node "for_range" (num 0 ++ [".."])))
      [a,",",b] body.items,false)::k.items
  | _, .range lo hi a body k =>
    (Tokens.each "for_simple" (node "for_range" (lo.tokens ++ [".."] ++ hi.tokens))
      [a] body.items,false)::k.items
  | _, .loop c inc body k =>
    let q := inc.items
    let tag := if q.isEmpty then "while_simple" else "while_cont"
    let post := if q.isEmpty then [] else [":","("] ++ stand q ++ [")"]
    (node tag (["while","("] ++ c.tokens ++ [")"] ++ post ++ block body.items),false)::k.items
  | _, .allocWords a n x v k =>
    alloc a.name x (ident "usize") n.tokens v.tokens ++ k.items
  | _, .allocFlags a n x v k =>
    alloc a.name x (ident "bool") n.tokens v.tokens ++ k.items

def Fn.tokens (f : Fn Γ r) : Tokens :=
  let out := match f.errors with
    | .none => r.tokens
    | .inferred => "!" :: r.tokens
    | .explicit => binary ("error_union","!") (ident "Error") r.tokens
  let proto := if Γ.length ≤ 1 then "fn_proto_simple" else "fn_proto_multi"
  let vis := if f.visible then ["pub"] else []
  node "fn_decl" (node proto (vis ++ ["fn",f.name,"("] ++ params Γ ++ [")"] ++ out)
    ++ block f.body.items)

/-- Both projections refer to the same intrinsically typed function.
The first component is checked against a fresh compiler parse. -/
def Validates (source : Tokens) (program : Fn Γ r) (claim : Fn Γ r → Prop) :=
  program.tokens = source ∧ claim program

end AtgCheck.Zig
