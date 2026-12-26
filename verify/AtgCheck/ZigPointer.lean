import AtgCheck.ZigFrame

/-! Single-use element pointers in a for loop. The direct semantics
stores through the captured slice position. The lowered command
indexes the array using the loop counter. A frame proof justifies
that the intervening while loop cannot move that counter. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Pointer

def store (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (pos : ℕ)
    (x : Expr Γ .word) (tail : Cmd r Γ) (s : Store Γ) : Run (Store Γ) (Val r) :=
  Run.expect s (x.eval p f s) fun v =>
    Run.expect s (write (dst.read s) pos v) fun out => tail.exec p fuel f (dst.set s out)

theorem store_eq (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (pos : Ref Γ .word)
    (x : Expr Γ .word) (tail : Cmd r Γ) (s : Store Γ) :
    store p fuel f dst (pos.read s) x tail s =
      (Cmd.put dst (.var pos) x tail).exec p fuel f s := rfl

inductive Cursor (r : Ty) (Γ : Ctx)
  | put (x : Expr Γ .word)
  | search (c : Expr Γ .boolean) (inc body : Cmd r Γ) (x : Expr Γ .word) (tail : Cmd r Γ)

namespace Cursor

def lower (dst : Ref Γ .buffer) (j : Ref Γ .word) : Cursor r Γ → Cmd r Γ
  | .put x => .put dst (.var j) x .done
  | .search c inc body x tail => .loop c inc body (.put dst (.var j) x tail)

def exec (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (pos : ℕ) :
    Cursor r Γ → Action (Store Γ) (Val r)
  | .put x => store p fuel f dst pos x .done
  | .search c inc body x tail => fun s =>
    Run.bind (Run.repeatWhile (fun y => c.eval p f y) (body.exec p fuel f)
      (inc.exec p fuel f) fuel s) (store p fuel f dst pos x tail)

def fixed (j : Ref Γ .word) : Cursor r Γ → Bool
  | .put _ => true
  | .search _ inc body _ _ => !inc.targets.contains j.name && !body.targets.contains j.name

theorem compiled (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (j : Ref Γ .word)
    (c : Cursor r Γ) (h : c.fixed j = true) (s : Store Γ) :
    c.exec p fuel f dst (j.read s) s = (c.lower dst j).exec p fuel f s := by
  cases c with
  | put => rfl
  | search test inc body x tail =>
    simp only [fixed,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    have stable := Run.Stable.loop (fun y => test.eval p f y) fuel
      (body.frame p fuel f j h.2) (inc.frame p fuel f j h.1) s
    simp only [exec,lower,Cmd.exec]
    generalize Run.repeatWhile _ _ _ _ s = out at stable ⊢
    unfold Run.bind
    cases out.2 with
    | next =>
      rw [← show j.read out.1 = j.read s from stable]
      rfl
    | _ => rfl

open Tokens

def assignment (name : String) (x : Expr Γ .word) : Tokens × Bool :=
  (Tokens.assign (node "deref" (ident name ++ [".*"])) x.tokens,true)

def items (name : String) : Cursor r Γ → Items
  | .put x => [assignment name x]
  | .search c inc body x tail => (Cmd.loop c inc body .done).items ++ assignment name x :: tail.items

end Cursor
end Pointer
end AtgCheck.Zig
