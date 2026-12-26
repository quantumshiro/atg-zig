import AtgCheck.ZigCapture
import AtgCheck.ZigSizeStep

/-! Compound update of an array element. The source evaluates the
index once. Index expressions in this fragment have no write effects.
Consequently the indexed assignment in the lowered code is equivalent,
including failures when reading or writing an invalid slot. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

namespace Pointer

def modify (p : ℕ) (f : Imports) (dst : Ref Γ .buffer) (i : Expr Γ .word) (op : Bin)
    (x : Expr Γ .word) (k : Action (Store Γ) (Val r)) : Action (Store Γ) (Val r) :=
  fun s => Run.expect s (i.eval p f s) fun j =>
    Run.expect s (load (dst.read s) j) fun a =>
      Run.expect s (x.eval p f s) fun b =>
        Run.expect s (op.eval p .ptr a b) fun y =>
          Run.expect s (write (dst.read s) j y) fun out => k (dst.set s out)

theorem modify_eq (p fuel : ℕ) (f : Imports) (dst : Ref Γ .buffer) (i : Expr Γ .word)
    (op : Bin) (x : Expr Γ .word) (k : Cmd r Γ) :
    modify (r := r) p f dst i op x (k.exec p fuel f) =
      (Cmd.put dst i (.bin op (.slot (.var dst) i) x) k).exec p fuel f := by
  funext s
  unfold modify
  rw [Cmd.exec]
  simp only [Expr.eval,ok_bind]
  cases i.eval p f s with
  | error => rfl
  | ok j =>
    simp only [ok_bind,Run.expect_ok]
    cases load (dst.read s) j with
    | error => rfl
    | ok a =>
      simp only [ok_bind,Run.expect_ok]
      cases x.eval p f s <;> rfl

end Pointer
end AtgCheck.Zig
