import AtgCheck.ZigPointerStmt

/-! Syntax traces for source programs with element captures. The
behavioral claim refers to the direct source interpreter. The
translation theorem also checks equality to the core evaluator. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Pointer
open Tokens

def Stmt.items : {Γ : Ctx} → Stmt r Γ → Items
  | _, .plain c => c.items
  | _, .localWord n annot x k =>
    (decl n true (if annot then Ty.word.tokens else []) x.tokens,true)::k.items
  | _, .guard c b k =>
    (node "if_simple" (["if","("] ++ c.tokens ++ [")"] ++ stand b.items),true)::k.items
  | _, .update i op x k =>
    (binary (Tokens.update op) (ident i.name) x.tokens,true)::k.items
  | _, .loop c body k =>
    (node "while_simple" (["while","("] ++ c.tokens ++ [")"] ++ block body.items),false)::k.items
  | _, .setOp dst i op x k =>
    (binary (Tokens.update op) (index (ident dst.name) i.tokens) x.tokens,true)::k.items
  | _, .pointers dst lo ptr j c k => Pointer.items dst lo ptr j c :: k.items

structure Program (Γ : Ctx) (r : Ty) where
  name : String
  fallible : Bool
  body : Stmt r Γ

namespace Program

def lower (c : Program Γ r) : Fn Γ r :=
  ⟨c.name,true,if c.fallible then .inferred else .none,c.body.lower⟩

def tokens (c : Program Γ r) : Tokens :=
  let ty := if c.fallible then "!" :: r.tokens else r.tokens
  let tag := if Γ.length ≤ 1 then "fn_proto_simple" else "fn_proto_multi"
  node "fn_decl" (node tag (["pub","fn",c.name,"("] ++ params Γ ++ [")"] ++ ty)
    ++ block c.body.items)

def run (c : Program Γ r) (p fuel : ℕ) (f : Imports) (s : Store Γ) :
    Store Γ × Result (Val r) :=
  let out := c.body.exec p fuel f s
  (out.1,finish (r := r) out.2)

theorem compiled (c : Program Γ r) (h : c.body.captures = true) :
    c.run = c.lower.run := by
  funext p fuel f s
  rw [run,c.body.compiled p fuel f h]
  rfl

end Program

def Aligned (source : Tokens) (c : Program Γ r) (claim : Program Γ r → Prop) : Prop :=
  c.tokens = source ∧ c.body.captures = true ∧ c.lower.coherent = true ∧
    c.run = c.lower.run ∧ claim c

theorem certified {source : Tokens} {c : Program Γ r} {claim : Program Γ r → Prop}
    (ht : c.tokens = source) (hc : c.body.captures = true)
    (hv : c.lower.coherent = true) (h : claim c) :
    Aligned source c claim := ⟨ht,hc,hv,c.compiled hc,h⟩

end Pointer
end AtgCheck.Zig
