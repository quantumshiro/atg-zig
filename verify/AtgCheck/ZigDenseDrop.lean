import AtgCheck.ZigDenseLoop
import AtgCheck.ZigDenseDeferred

/-! Hiding a mutable local. On leaving its scope the updated
value disappears, while the surrounding bindings, heap and exact
control-flow outcome remain. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
variable {S T : Type} {again : Bool} {post : Heap K → Prop} {err : Heap K → Stop → Prop}

def Control.drop (x : Run ((T × S) × Heap K) A) : Run (S × Heap K) A :=
  ((x.1.1.2,x.1.2),x.2)

theorem Control.push_drop (v : T) (body : Action ((T × S) × Heap K) A)
    (s : S) (h : Heap K) : push v body (s,h) = drop (body ((v,s),h)) := rfl

theorem Stable.drop {s : S} {v : T} {y : Run ((T × S) × Heap K) A}
    (q : Stable again (v,s) post err y) : Stable again s post err (Control.drop y) := by
  cases q with
  | @next z hz => exact Progress.next ⟨congrArg Prod.snd hz.1,hz.2⟩
  | @again z hg hz => exact Progress.again hg ⟨congrArg Prod.snd hz.1,hz.2⟩
  | @halt z _ hz => exact Progress.halt ⟨congrArg Prod.snd hz.1,hz.2⟩

theorem Control.drop_next (v : T) (s : S) (h : Heap K) :
    drop (A := A) (Run.pure ((v,s),h)) = Run.pure (s,h) := rfl

theorem Control.drop_halt (v : T) (s : S) (h : Heap K) (e : Stop) :
    drop (A := A) (((v,s),h),.halt e) = ((s,h),.halt e) := rfl

namespace Code

theorem declare {n : String} {v : Term Γ a} {x : Value K a} {mv ann : Bool}
    {k : Code r ((n,a)::Γ)} (hx : v.eval p h f s = .ok x) :
    (decl n mv ann v k).exec p fuel f (s,h) = Control.drop (k.exec p fuel f ((x,s),h)) := by
  rw [exec,hx,Run.expect_ok,Control.push_drop]

theorem binding {n : String} {v : Call Γ a} {x : Value K a} {mv : Bool}
    {k : Code r ((n,a)::Γ)} (hx : v.eval p f s h = (h',.ok x)) :
    (bind n mv v k).exec p fuel f (s,h) = Control.drop (k.exec p fuel f ((x,s),h')) := by
  rw [exec,hx,Control.accept_ok,Control.push_drop]

theorem written {act : Write Γ} {k : Code r Γ} (hx : act.eval p f s h = (h',.ok ())) :
    (write act k).exec p fuel f (s,h) = k.exec p fuel f (s,h') := by
  rw [exec,hx,Control.accept_ok]

theorem run_loop {cond : Term Γ .boolean} (body k : Code r Γ)
    {u : Stack K Γ}
    (hx : Run.repeatWhile (fun y : State K Γ => cond.eval p y.2 f y.1)
      (body.exec p fuel f) Run.pure fuel (s,h) = Run.pure (u,h')) :
    (loop cond body k).exec p fuel f (s,h) = k.exec p fuel f (u,h') := by
  rw [exec,hx,Run.bind_next]

end Code
end AtgCheck.Zig.Dense
