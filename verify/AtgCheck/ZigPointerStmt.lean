import AtgCheck.ZigPointerUpdate

/-! Extension of the typed command fragment with element captures.
Every statement has a direct semantics and a lowering to the original
command language. The proof applies to arbitrary programs passing the
capture checks, even for interrupted executions. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Pointer

inductive Stmt (r : Ty) : Ctx → Type
  | plain {Γ : Ctx} (c : Cmd r Γ) : Stmt r Γ
  | localWord {Γ : Ctx} (n : String) (annot : Bool) (x : Expr Γ .word)
      (k : Stmt r ((n,.word)::Γ)) : Stmt r Γ
  | guard {Γ : Ctx} (cond : Expr Γ .boolean) (body : Cmd r Γ) (k : Stmt r Γ) : Stmt r Γ
  | update {Γ : Ctx} (i : Ref Γ .word) (op : Bin) (x : Expr Γ .word) (k : Stmt r Γ) : Stmt r Γ
  | loop {Γ : Ctx} (c : Expr Γ .boolean) (body k : Stmt r Γ) : Stmt r Γ
  | setOp {Γ : Ctx} (dst : Ref Γ .buffer) (i : Expr Γ .word) (op : Bin)
      (x : Expr Γ .word) (k : Stmt r Γ) : Stmt r Γ
  | pointers {Γ : Ctx} (dst : Ref Γ .buffer) (lo : Option (Expr Γ .word)) (ptr j : String)
      (cursor : Cursor r ((j,.word)::Γ)) (k : Stmt r Γ) : Stmt r Γ

namespace Stmt

def lower : {Γ : Ctx} → Stmt r Γ → Cmd r Γ
  | _, .plain c => c
  | _, .localWord n ann x k => .decl n true ann x k.lower
  | _, .guard c body k => .guard c body k.lower
  | _, .update i op x k => .update i op x k.lower
  | _, .loop c body k => .loop c .done body.lower k.lower
  | _, .setOp dst i op x k => .put dst i (.bin op (.slot (.var dst) i) x) k.lower
  | _, .pointers dst lo _ j c k => lowered dst lo j c k.lower

def captures : {Γ : Ctx} → Stmt r Γ → Bool
  | _, .plain _ => true
  | _, .localWord _ _ _ k => k.captures
  | _, .guard _ _ k => k.captures
  | _, .update _ _ _ k => k.captures
  | _, .loop _ body k => body.captures && k.captures
  | _, .setOp _ _ _ _ k => k.captures
  | Γ, .pointers _ _ ptr j c k => fresh Γ ptr && ptr != j && c.fixed r0 && k.captures

def exec (p fuel : ℕ) (f : Imports) : {Γ : Ctx} → Stmt r Γ → Action (Store Γ) (Val r)
  | _, .plain c => c.exec p fuel f
  | _, .localWord _ _ x k => fun s =>
    Run.expect s (x.eval p f s) fun v => Run.enter s v (k.exec p fuel f)
  | _, .guard c b k => fun s => Run.expect s (c.eval p f s) fun q =>
    if q then Run.bind (b.exec p fuel f s) (k.exec p fuel f) else k.exec p fuel f s
  | _, .update i op x k => fun s => Run.expect s (x.eval p f s) fun a =>
    Run.expect s (op.eval p .ptr (i.read s) a) fun b => k.exec p fuel f (i.set s b)
  | _, .loop c b k => fun s =>
    Run.bind (Run.repeatWhile (fun y => c.eval p f y) (b.exec p fuel f) Run.pure fuel s)
      (k.exec p fuel f)
  | _, .setOp dst i op x k => modify (r := r) p f dst i op x (k.exec p fuel f)
  | _, .pointers dst lo _ j c k => capture p fuel f dst lo j c (k.exec p fuel f)

theorem compiled (p fuel : ℕ) (f : Imports) (c : Stmt r Γ) (h : c.captures = true) :
    c.exec p fuel f = c.lower.exec p fuel f := by
  induction c with
  | plain => rfl
  | localWord _ _ _ _ ih | guard _ _ _ ih | update _ _ _ _ ih =>
    rw [exec,lower,ih h]
    rfl
  | loop _ _ _ ib ik =>
    have q := (Bool.and_eq_true _ _).mp h
    rw [exec,lower,ib q.1,ik q.2]
    rfl
  | setOp _ _ _ _ _ ih =>
    rw [exec,lower,ih h]
    exact modify_eq _ _ _ _ _ _ _ _
  | pointers _ _ _ _ _ _ ih =>
    simp only [captures,Bool.and_eq_true] at h
    rw [exec,lower,ih h.2]
    exact eliminate _ _ _ _ _ _ _ _ h.1.2

end Stmt
end Pointer
end AtgCheck.Zig
