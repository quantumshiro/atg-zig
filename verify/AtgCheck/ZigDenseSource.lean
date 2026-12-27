import AtgCheck.ZigDenseActionSource

/-! Declaration projection for the dense fragment. Single-statement
loops and braced bodies retain their different AST and semicolon
positions, including a braced loop nested as a single statement. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
open Tokens Syntax

namespace Syntax

def body (braces : Bool) (xs : Items) := if braces then block xs else
  match xs with
  | [(x,_)] => x
  | _ => block xs

def forLoop (tag : String) (sources captures : Tokens) (braces : Bool) (xs : Items) :
    Tokens × Bool :=
  (node tag (["for","("] ++ sources ++ [")","|"] ++ captures ++ ["|"] ++ body braces xs),!braces)

def poison (n : String) := assign (deref (ident n)) (ident "undefined")

def params (q : Receiver) : Env → Tokens
  | [] => []
  | (n,t)::Γ => [n,":"] ++ t.tokens q ++ (if Γ.isEmpty then [] else "," :: params q Γ)

end Syntax

def Code.items (q : Receiver) : {Γ : Env} → Code r Γ → Items
  | _, .done => []
  | _, .again => [(node "continue" ["continue"],true)]
  | _, .leave => [(node "break" ["break"],true)]
  | _, .ret v => [(Family.Syntax.ret v.tokens,true)]
  | _, .tail call => [(Family.Syntax.ret call.tokens,true)]
  | _, .err e => [(fail e.name,true)]
  | _, .decl (a := a) n mv annot v k =>
    (Tokens.decl n mv (if annot then a.tokens q else []) v.tokens,true)::k.items q
  | _, .bind n mv call k =>
    (Tokens.decl n mv [] (checked call.tokens),true)::k.items q
  | _, .assign i v k => (Tokens.assign (ident i.name) v.tokens,true)::k.items q
  | _, .update op i v k => (binary (Tokens.update op) (ident i.name) v.tokens,true)::k.items q
  | _, .poisonM i k => (poison i.name,true)::k.items q
  | _, .poisonT i k => (poison i.name,true)::k.items q
  | _, .write w k => (w.tokens,true)::k.items q
  | _, .cleanup errOnly w k =>
    let tag := if errOnly then "errdefer" else "defer"
    (node tag (tag::w.tokens),true)::k.items q
  | _, .guard br c b k =>
    (Family.Syntax.when c.tokens (body br (b.items q)),!br)::k.items q
  | _, .branch c yes no k =>
    (Family.Syntax.alt c.tokens (block (yes.items q)) (block (no.items q)),false)::k.items q
  | _, .loop c b k =>
    (node "while_simple" (["while","("] ++ c.tokens ++ [")"] ++ block (b.items q)),false)::k.items q
  | _, .each br x xs b k =>
    forLoop "for_simple" xs.tokens (xs.capture x) br (b.items q)::k.items q
  | _, .zip br x y xs ys b k =>
    forLoop "for" (comma xs.tokens ys.tokens) (comma (xs.capture x) (ys.capture y))
      br (b.items q)::k.items q
  | _, .triple br x y z xs ys zs b k =>
    forLoop "for" (comma xs.tokens (comma ys.tokens zs.tokens))
      (comma (xs.capture x) (comma (ys.capture y) (zs.capture z))) br (b.items q)::k.items q

def Method.tokens (m : Method Γ r) : Tokens :=
  let out := (if m.fallible then ["!"] else []) ++ r.tokens m.receiver
  let proto := if Γ.length ≤ 1 then "fn_proto_simple" else "fn_proto_multi"
  let vis := if m.exported then ["pub"] else []
  node "fn_decl" (node proto (vis ++ ["fn",m.name,"("] ++
    Syntax.params m.receiver Γ ++ [")"] ++ out) ++ block (m.body.items m.receiver))

end AtgCheck.Zig.Dense
