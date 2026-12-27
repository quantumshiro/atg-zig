import AtgCheck.ZigDenseLocals

/-! Outcome equations for well-scoped cleanup. The final lexical
state is used, so a release of mutable storage can only be hoisted
if its binding is unchanged. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
variable {body : Code r Γ} {release : Write Γ} {g : Heap K} {e : Fault} {x : Value K r}

def Control.safe (y : Result A) : Prop :=
  match y with
  | .ok _ | .error (.err _) => True
  | _ => False

def Outcome.after (onlyError : Bool) (free : Effect K Unit) (y : Outcome K A) : Outcome K A :=
  if y.2.isOk && onlyError then y
  else (free y.1).seq (fun _ g => (g,y.2))

theorem output_cleanup (onlyError : Bool) (free : Stack K Γ → Effect K Unit)
    (y : Run (State K Γ) (Value K r)) (safe : Control.safe (finish K (r := r) y.2)) :
    output (r := r) (Γ := Γ) (Control.cleanup onlyError free y) =
      Outcome.after onlyError (free y.1.1) (output (r := r) (Γ := Γ) y) := by
  rcases y with ⟨⟨s,h⟩,q⟩
  cases hf : free s h with
  | mk g v =>
    cases v <;> cases onlyError <;> cases q <;>
      simp only [Control.cleanup,Control.shouldClean,hf,Bool.not_true,Bool.not_false,if_true,
        Control.accept_ok,Control.accept_err,output,Outcome.after,Outcome.seq_ok,
        Outcome.seq_error] at safe ⊢ <;>
      first | rfl | (cases r <;> first | contradiction | rfl) | skip
    all_goals
      rename_i reason
      cases reason <;> first | contradiction | rfl

namespace Code

theorem run_cleanup (onlyError : Bool) (release : Write Γ) (body : Code r Γ)
    (safe : Control.safe (body.run p fuel f s h).2) :
    (cleanup onlyError release body).run p fuel f s h =
      Outcome.after onlyError (release.eval p f (body.exec p fuel f (s,h)).1.1)
        (body.run p fuel f s h) := by
  rw [run,exec]
  exact output_cleanup onlyError (fun t g => release.eval p f t g) _ safe

theorem run_free_words (onlyError : Bool) (a : Slot Γ .allocator) (v : Slot Γ .words)
    (body : Code r Γ) (ha : a.name ∉ body.targets) (hv : v.name ∉ body.targets)
    (safe : Control.safe (body.run p fuel f s h).2) :
    (cleanup onlyError (.freeWords (.read a) (.read v)) body).run p fuel f s h =
      Outcome.after onlyError (fun g => g.free (a.get s) .index (v.get s))
        (body.run p fuel f s h) := by
  have ax : a.get (body.exec p fuel f (s,h)).1.1 = a.get s := frame p fuel f body a ha (s,h)
  have vx : v.get (body.exec p fuel f (s,h)).1.1 = v.get s := frame p fuel f body v hv (s,h)
  rw [run_cleanup _ _ _ safe]
  change Outcome.after _ (fun g => g.free (a.get _) .index (v.get _)) _ = _
  rw [ax,vx]

end Code
end AtgCheck.Zig.Dense
