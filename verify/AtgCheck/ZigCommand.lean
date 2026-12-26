import AtgCheck.ZigControl

/-! Scoped commands. Slots use typed de Bruijn references. Popping a
scope discards local storage and preserves writes to outer slots. The
two allocation forms model the complete alloc, errdefer and memset
sequence for one fresh output. They take an explicit grant bit. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

inductive Cmd (r : Ty) : Ctx → Type
  | done {Γ : Ctx} : Cmd r Γ
  | ret {Γ : Ctx} (x : Expr Γ r) : Cmd r Γ
  | err {Γ : Ctx} (e : Fault) : Cmd r Γ
  | leave {Γ : Ctx} : Cmd r Γ
  | again {Γ : Ctx} : Cmd r Γ
  | decl {Γ : Ctx} {t : Ty} (name : String) (mutable annot : Bool)
      (x : Expr Γ t) (k : Cmd r ((name,t)::Γ)) : Cmd r Γ
  | assign {Γ : Ctx} {t : Ty} (i : Ref Γ t) (x : Expr Γ t) (k : Cmd r Γ) : Cmd r Γ
  | update {Γ : Ctx} {w : Width} (i : Ref Γ (.u w)) (op : Bin) (x : Expr Γ (.u w))
      (k : Cmd r Γ) : Cmd r Γ
  | put {Γ : Ctx} (dst : Ref Γ .buffer) (i x : Expr Γ .word) (k : Cmd r Γ) : Cmd r Γ
  | mark {Γ : Ctx} (dst : Ref Γ .flags) (i : Expr Γ .word) (x : Expr Γ .boolean)
      (k : Cmd r Γ) : Cmd r Γ
  | invoke {Γ : Ctx} (x : Expr Γ .void) (k : Cmd r Γ) : Cmd r Γ
  | guard {Γ : Ctx} (c : Expr Γ .boolean) (body k : Cmd r Γ) : Cmd r Γ
  | each {Γ : Ctx} (xs : Expr Γ .view) (name : String) (body : Cmd r ((name,.word)::Γ))
      (k : Cmd r Γ) : Cmd r Γ
  | zip {Γ : Ctx} (xs ys : Expr Γ .view) (a b : String)
      (body : Cmd r ((a,.word)::(b,.word)::Γ)) (k : Cmd r Γ) : Cmd r Γ
  | indexed {Γ : Ctx} (xs : Expr Γ .view) (a b : String)
      (body : Cmd r ((a,.word)::(b,.word)::Γ)) (k : Cmd r Γ) : Cmd r Γ
  | range {Γ : Ctx} (lo hi : Expr Γ .word) (name : String)
      (body : Cmd r ((name,.word)::Γ)) (k : Cmd r Γ) : Cmd r Γ
  | loop {Γ : Ctx} (c : Expr Γ .boolean) (inc body k : Cmd r Γ) : Cmd r Γ
  | allocWords {Γ : Ctx} (a : Ref Γ .allocator) (n : Expr Γ .word)
      (name : String) (x : Expr Γ .word) (body : Cmd r ((name,.buffer)::Γ)) : Cmd r Γ
  | allocFlags {Γ : Ctx} (a : Ref Γ .allocator) (n : Expr Γ .word)
      (name : String) (x : Expr Γ .boolean) (body : Cmd r ((name,.flags)::Γ)) : Cmd r Γ

namespace Cmd
open Run

def exec (p fuel : ℕ) (f : Imports) :
    {Γ : Ctx} → Cmd r Γ → Action (Store Γ) (Val r)
  | _, .done, σ => Run.pure σ
  | _, .ret x, σ => expect σ (x.eval p f σ) fun a => (σ,.yield a)
  | _, .err e, σ => (σ,.halt (.err e))
  | _, .leave, σ => (σ,.leave)
  | _, .again, σ => (σ,.again)
  | _, .decl _ _ _ x k, σ =>
    expect σ (x.eval p f σ) fun v => enter σ v (k.exec p fuel f)
  | _, .assign i x k, σ =>
    expect σ (x.eval p f σ) fun v => k.exec p fuel f (i.set σ v)
  | _, .update (w := w) i op x k, σ =>
    expect σ (x.eval p f σ) fun v =>
      expect σ (op.eval p w (i.read σ) v) fun y => k.exec p fuel f (i.set σ y)
  | _, .put dst i x k, σ =>
    expect σ (i.eval p f σ) fun j => expect σ (x.eval p f σ) fun v =>
      expect σ (write (dst.read σ) j v) fun out => k.exec p fuel f (dst.set σ out)
  | _, .mark dst i x k, σ =>
    expect σ (i.eval p f σ) fun j => expect σ (x.eval p f σ) fun v =>
      expect σ (write (dst.read σ) j v) fun out => k.exec p fuel f (dst.set σ out)
  | _, .invoke x k, σ => expect σ (x.eval p f σ) fun _ => k.exec p fuel f σ
  | _, .guard c body k, σ => expect σ (c.eval p f σ) fun b =>
    if b then Run.bind (body.exec p fuel f σ) (k.exec p fuel f) else k.exec p fuel f σ
  | _, .each xs _ body k, σ => expect σ (xs.eval p f σ) fun as =>
    Run.bind (Run.each (body.exec p fuel f) as σ) (k.exec p fuel f)
  | _, .zip xs ys _ _ body k, σ => expect σ (xs.eval p f σ) fun as =>
    expect σ (ys.eval p f σ) fun bs =>
      if as.length = bs.length then
        Run.bind (Run.zip (body.exec p fuel f) as bs σ) (k.exec p fuel f)
      else (σ,.halt (.trap .lengthMismatch))
  | _, .indexed xs _ _ body k, σ => expect σ (xs.eval p f σ) fun as =>
    Run.bind (Run.indexed (body.exec p fuel f) as 0 σ) (k.exec p fuel f)
  | _, .range lo hi _ body k, σ => expect σ (lo.eval p f σ) fun l =>
    expect σ (hi.eval p f σ) fun h =>
      if l ≤ h then
        Run.bind (Run.each (body.exec p fuel f) (List.range' l (h-l)) σ) (k.exec p fuel f)
      else (σ,.halt (.trap .overflow))
  | _, .loop c inc body k, σ =>
    Run.bind (repeatWhile (fun y => c.eval p f y) (body.exec p fuel f) (inc.exec p fuel f)
      fuel σ) (k.exec p fuel f)
  | _, .allocWords a n _ x body, σ =>
    expect σ (n.eval p f σ) fun m =>
      if a.read σ then expect σ (x.eval p f σ) fun v =>
        enter σ (List.replicate m (some v)) (body.exec p fuel f)
      else (σ,.halt (.err .outOfMemory))
  | _, .allocFlags a n _ x body, σ =>
    expect σ (n.eval p f σ) fun m =>
      if a.read σ then expect σ (x.eval p f σ) fun v =>
        enter σ (List.replicate m (some v)) (body.exec p fuel f)
      else (σ,.halt (.err .outOfMemory))

end Cmd

inductive Errors
  | none | inferred | explicit
  deriving DecidableEq, Repr

structure Fn (Γ : Ctx) (r : Ty) where
  name : String
  visible : Bool
  errors : Errors
  body : Cmd r Γ

def finish {r : Ty} (x : Flow (Val r)) : Result (Val r) :=
  match x with
  | .yield a => .ok a
  | .halt e => .error e
  | .next => if h : r = .void then h.symm ▸ (Except.ok () : Result (Val .void))
      else .error (.trap .missingReturn)
  | .leave | .again => .error (.trap .badControl)

def Fn.run (fnc : Fn Γ r) (p fuel : ℕ) (f : Imports) (σ : Store Γ) :
    Store Γ × Result (Val r) :=
  let out := fnc.body.exec p fuel f σ
  (out.1,finish (r := r) out.2)

end AtgCheck.Zig
