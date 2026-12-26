import AtgCheck.ZigPointer

/-! Compiler model for two synchronized for iterators. One yields
element addresses in a slice, the other a counter with the same
origin. Captured addresses never escape the iteration. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Pointer
variable {S α : Type}

def attached (body : ℕ → Action (ℕ × S) α) : Action (ℕ × ℕ × S) α :=
  fun s =>
    let out := body s.1 s.2
    ((s.1,out.1),out.2)

theorem synchronized (body : ℕ → Action (ℕ × S) α) (normal : Action (ℕ × S) α)
    (eq : ∀ j s, body j (j,s) = normal (j,s)) (l n : ℕ) (s : S) :
    Run.indexed (attached body) (List.range' l n) l s =
      Run.each normal (List.range' l n) s := by
  induction n generalizing l s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,Run.indexed,Run.each]
    have act : Run.pop (Run.pop (attached body (l,l,s))) = Run.enter s l normal := by
      simp [attached,Run.pop,Run.enter,eq]
    rw [act]
    exact congrArg (Run.step _) (funext (ih (l+1)))

def origin (lo : Option (Expr Γ .word)) : Expr Γ .word := lo.getD (.lit 0)

def capture (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (lo : Option (Expr Γ .word))
    (j : String) (c : Cursor r ((j,.word)::Γ)) (tail : Action (Store Γ) (Val r)) :
    Action (Store Γ) (Val r) := fun s =>
  Run.expect s ((origin lo).eval p f s) fun l =>
    let upper := (dst.read s).length
    if l ≤ upper then
      Run.bind (Run.indexed (attached (fun pos => c.exec p fuel f dst.next pos))
        (List.range' l (upper-l)) l s) tail
    else (s,.halt (.trap .overflow))

def lowered (dst : Ref Γ .buffer) (lo : Option (Expr Γ .word))
    (j : String) (c : Cursor r ((j,.word)::Γ)) (k : Cmd r Γ) : Cmd r Γ :=
  .range (origin lo) (.capacity (.var dst)) j (c.lower dst.next r0) k

theorem eliminate (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer)
    (lo : Option (Expr Γ .word)) (j : String) (c : Cursor r ((j,.word)::Γ))
    (k : Cmd r Γ) (hc : c.fixed r0 = true) :
    capture p fuel f dst lo j c (k.exec p fuel f) =
      (lowered dst lo j c k).exec p fuel f := by
  funext s
  have eq := synchronized (fun pos => c.exec p fuel f dst.next pos)
    ((c.lower dst.next r0).exec p fuel f)
    (fun n y => c.compiled p fuel f dst.next r0 hc (n,y))
  unfold capture
  simp only [eq]
  rfl

open Tokens

def items (dst : Ref Γ .buffer) (lo : Option (Expr Γ .word))
    (ptr j : String) (c : Cursor r ((j,.word)::Γ)) : Tokens × Bool :=
  let buf := match lo with
    | none => ident dst.name
    | some e => node "slice_open" (ident dst.name ++ ["["] ++ e.tokens ++ ["..","]"])
  let idx := node "for_range" ((origin lo).tokens ++ [".."])
  let args := ["for","("] ++ comma buf idx ++ [")","|","*",ptr,",",j,"|"]
  (node "for" (args ++ stand (c.items ptr)),match c with
    | .put _ => true
    | .search .. => false)

end Pointer
end AtgCheck.Zig
