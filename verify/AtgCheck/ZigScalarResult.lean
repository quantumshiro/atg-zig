import AtgCheck.ZigScalarEval

/-! Local equational rules for evaluating scalar declarations.
They expose the control effects of failing an expression in a guard
or initializer, which can abort the enclosing method. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}

def Code.result (p fuel : ℕ) (f : Links) (s : Store Γ) (c : Code r Γ) : Result (Data r) :=
  returned (c.exec p fuel f s).2

theorem Method.result (m : Method Γ r) (p fuel : ℕ) (f : Links) (s : Store Γ) :
    m.run p fuel f s = m.body.result p fuel f s := rfl

namespace Code
variable {p fuel : ℕ} {f : Links} {s : Store Γ}

theorem result_ret (x : Term Γ r) :
    (ret x).result p fuel f s = x.eval p f s := direct _ _ _ _ _

theorem result_decl (n : String) (m h : Bool) (x : Term Γ (.value t)) (k : Code r ((n,t)::Γ)) :
    (decl n m h x k).result p fuel f s =
      (x.eval p f s >>= fun v => k.result p fuel f (v,s)) := by
  rw [result,exec]
  cases x.eval p f s <;> rfl

theorem result_guard_error (c : Term Γ B) (e : Fault) (k : Code r Γ) :
    (guard c (err e) k).result p fuel f s =
      (c.eval p f s >>= fun b => if b then .error (.err e) else k.result p fuel f s) := by
  rw [result,exec]
  cases c.eval p f s with
  | error => rfl
  | ok b => cases b <;> rfl

theorem result_guard_return (c : Term Γ B) (x : Term Γ r) (k : Code r Γ) :
    (guard c (ret x) k).result p fuel f s =
      (c.eval p f s >>= fun b => if b then x.eval p f s else k.result p fuel f s) := by
  rw [result,exec]
  cases c.eval p f s with
  | error => rfl
  | ok b =>
    cases b with
    | false => rfl
    | true =>
      simp only [Run.expect_ok,if_true,ok_bind,exec]
      cases x.eval p f s <;> rfl

end Code
end AtgCheck.Zig.Scalar
