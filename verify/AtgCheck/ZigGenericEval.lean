import AtgCheck.ZigGenericOps

/-! Execution of the generic fragment. An assignment updates its
typed lexical slot. The interpreter shares the control-flow machine
with the array and scalar fragments, including early errors and
the exact number of while-body iterations available. -/
namespace AtgCheck.Zig.Family
variable {K L : Type} {Γ : Env} {a b c r : TypeTag} {w u : Width}

inductive Code (r : TypeTag) : Env → Type
  | done {Γ : Env} : Code r Γ
  | ret {Γ : Env} (x : Term Γ r) : Code r Γ
  | err {Γ : Env} (e : Fault) : Code r Γ
  | nonFinite {Γ : Env} : Code r Γ
  | complexDiv {Γ : Env} : Code r Γ
  | decl {Γ : Env} {a : TypeTag} (n : String) (annot : Bool)
      (v : Term Γ a) (k : Code r ((n,a)::Γ)) : Code r Γ
  | assign {Γ : Env} {a : TypeTag} (i : Slot Γ a) (v : Term Γ a) (k : Code r Γ) : Code r Γ
  | add {Γ : Env} (i : Slot Γ (.nat .w32)) (v : Term Γ (.nat .w32))
      (k : Code r Γ) : Code r Γ
  | halve {Γ : Env} (i : Slot Γ (.nat .ptr)) (k : Code r Γ) : Code r Γ
  | guard {Γ : Env} (c : Term Γ .boolean) (body k : Code r Γ) : Code r Γ
  | loop {Γ : Env} (c : Term Γ .boolean) (inc body k : Code r Γ) : Code r Γ

def Code.exec (p fuel : ℕ) (f : Frame K) :
    {Γ : Env} → Code r Γ → Action (Stack K Γ) (Value K r)
  | _, .done, s => Run.pure s
  | _, .ret x, s => Run.expect s (x.eval p f s) fun v => (s,.yield v)
  | _, .err e, s => (s,.halt (.err e))
  | _, .nonFinite, s | _, .complexDiv, s => (s,.halt (.trap .badControl))
  | _, .decl _ _ x k, s =>
    Run.expect s (x.eval p f s) fun v => Run.enter s v (k.exec p fuel f)
  | _, .assign i x k, s => Run.expect s (x.eval p f s) fun v => k.exec p fuel f (i.put s v)
  | _, .add i x k, s => Run.expect s (x.eval p f s) fun v =>
    Run.expect s (check p .w32 (i.get s + v)) fun y => k.exec p fuel f (i.put s y)
  | _, .halve i k, s => if 1 < p then k.exec p fuel f (i.put s (i.get s >>> 1))
      else (s,.halt (.trap .overflow))
  | _, .guard c body k, s => Run.expect s (c.eval p f s) fun b =>
    if b then Run.bind (body.exec p fuel f s) (k.exec p fuel f) else k.exec p fuel f s
  | _, .loop c inc body k, s =>
    Run.bind (Run.repeatWhile (fun y => c.eval p f y) (body.exec p fuel f)
      (inc.exec p fuel f) fuel s) (k.exec p fuel f)

structure Method (Γ : Env) (r : TypeTag) where
  name : String
  fallible : Bool
  body : Code r Γ

def Code.result (p fuel : ℕ) (f : Frame K) (s : Stack K Γ) (c : Code r Γ) :
    Result (Value K r) := Scalar.returned (c.exec p fuel f s).2

def Method.run (m : Method Γ r) (p fuel : ℕ) (f : Frame K) (s : Stack K Γ) :
    Result (Value K r) := m.body.result p fuel f s

namespace Code
variable {p fuel : ℕ} {f : Frame K} {s : Stack K Γ}

theorem result_ret (x : Term Γ r) :
    (ret x).result p fuel f s = x.eval p f s := by
  rw [result,exec]
  cases x.eval p f s <;> rfl

theorem result_decl (n : String) (annot : Bool) (v : Term Γ a) (k : Code r ((n,a)::Γ)) :
    (decl n annot v k).result p fuel f s =
      (v.eval p f s >>= fun x => k.result p fuel f (x,s)) := by
  rw [result,exec]
  cases v.eval p f s <;> rfl

theorem result_guard_return (c : Term Γ .boolean) (v : Term Γ r) (k : Code r Γ) :
    (guard c (ret v) k).result p fuel f s =
      (c.eval p f s >>= fun b => if b then v.eval p f s else k.result p fuel f s) := by
  rw [result,exec]
  cases c.eval p f s with
  | error => rfl
  | ok b =>
    cases b with
    | false => rfl
    | true =>
      simp only [Run.expect_ok,if_true,ok_bind,exec]
      cases v.eval p f s <;> rfl

theorem result_guard_error (c : Term Γ .boolean) (e : Fault) (k : Code r Γ) :
    (guard c (err e) k).result p fuel f s =
      (c.eval p f s >>= fun b => if b then .error (.err e) else k.result p fuel f s) := by
  rw [result,exec]
  cases c.eval p f s with
  | error => rfl
  | ok b => cases b <;> rfl

theorem result_guard_false {c : Term Γ .boolean} (body k : Code r Γ)
    (h : c.eval p f s = .ok false) :
    (guard c body k).result p fuel f s = k.result p fuel f s := by
  rw [result,exec,h]
  rfl

end Code
end AtgCheck.Zig.Family
