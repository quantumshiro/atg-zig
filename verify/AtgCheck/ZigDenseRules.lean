import AtgCheck.ZigDenseEval

/-! Equations for compositional reasoning about dense calls.
The projected outcome drops only stack-local data. In particular,
an action that fails after touching the heap exposes that heap. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

theorem output_push {u : String} (v : Value K a) (body : Action (State K ((u,a)::Γ)) (Value K r)) :
    output (r := r) (Γ := Γ) (Control.push v body (s,h)) =
      output (r := r) (Γ := ((u,a)::Γ)) (body ((v,s),h)) := rfl

namespace Code
variable {k : Code r Γ} {e : Stop} {o : Outcome K Unit} {name : String}

theorem run_ret (x : Term Γ r) : (ret x).run p fuel f s h = (h,x.eval p h f s) := by
  rw [run,exec]
  cases x.eval p h f s <;> rfl

theorem run_tail (x : Call Γ r) : (tail x).run p fuel f s h = x.eval p f s h := by
  rw [run,exec]
  cases x.eval p f s h with
  | mk _ x => cases x <;> rfl

theorem run_err (e : Fault) : (err (r := r) e).run p fuel f s h = (h,.error (.err e)) := rfl

theorem run_done : (done (r := .unit)).run p fuel f s h = (h,.ok ()) := rfl

theorem run_decl (n : String) (mv annot : Bool) (v : Term Γ a) (k : Code r ((n,a)::Γ)) :
    (decl n mv annot v k).run p fuel f s h =
      invoke h (v.eval p h f s) (fun x => k.run p fuel f (x,s)) := by
  rw [run,exec]
  cases v.eval p h f s <;> rfl

theorem run_bind (n : String) (mv : Bool) (v : Call Γ a) (k : Code r ((n,a)::Γ)) :
    (bind n mv v k).run p fuel f s h =
      Outcome.seq (v.eval p f s h) (fun x => k.run p fuel f (x,s)) := by
  rw [run,exec]
  cases v.eval p f s h with
  | mk _ x => cases x <;> rfl

theorem run_write (act : Write Γ) (k : Code r Γ) :
    (write act k).run p fuel f s h =
      Outcome.seq (act.eval p f s h) (fun _ => k.run p fuel f s) := by
  rw [run,exec]
  cases act.eval p f s h with
  | mk _ x => cases x <;> rfl

theorem run_guard_error (c : Term Γ .boolean) (e : Fault) (k : Code r Γ) (block : Bool) :
    (guard block c (err e) k).run p fuel f s h =
      invoke h (c.eval p h f s) (fun b g =>
        if b then (g,.error (.err e)) else k.run p fuel f s g) := by
  rw [run,exec]
  cases c.eval p h f s with
  | ok b => cases b <;> rfl
  | error => rfl

theorem run_guard_return (c : Term Γ .boolean) (x : Term Γ r) (k : Code r Γ) (block : Bool) :
    (guard block c (ret x) k).run p fuel f s h =
      invoke h (c.eval p h f s) (fun b g =>
        if b then (g,x.eval p g f s) else k.run p fuel f s g) := by
  rw [run,exec]
  cases c.eval p h f s with
  | ok b =>
    cases b with
    | false => rfl
    | true =>
      simp only [Run.expect_ok,if_true,invoke_ok,exec]
      cases x.eval p h f s <;> rfl
  | error => rfl

theorem run_skip (body k : Code r Γ) {c : Term Γ .boolean} (block : Bool)
    (hc : c.eval p h f s = .ok false) :
    (guard block c body k).run p fuel f s h = k.run p fuel f s h := by
  rw [run,exec,hc]
  rfl

end Code
end AtgCheck.Zig.Dense
