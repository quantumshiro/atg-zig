import AtgCheck.ZigScalarRules

/-! Rules for returning early from a block and for consuming one
iteration at a time. The enclosing call budget stays fixed when
the loop's own remaining budget decreases. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}

namespace Code
variable {p cap fuel : ℕ} {f : Links} {s y z : Store Γ}
variable {c : Term Γ B} {inc body next : Code r Γ}

lemma yield_of_result {x : Data r} (h : body.result p cap f s = .ok x) :
    (body.exec p cap f s).2 = .yield x := by
  unfold result at h
  cases he : (body.exec p cap f s).2 <;> rw [he,returned] at h <;> cases h
  rfl

theorem guard_true {x : Data r} (hc : c.eval p f s = .ok true)
    (hb : body.result p cap f s = .ok x) (next : Code r Γ) :
    (guard c body next).result p cap f s = .ok x := by
  rw [result,exec,hc,Run.expect_ok,if_pos rfl,Run.bind,yield_of_result hb]
  exact hb

theorem guard_false (hc : c.eval p f s = .ok false) (body next : Code r Γ) :
    (guard c body next).result p cap f s = next.result p cap f s := by
  rw [result,exec,hc,Run.expect_ok]
  rfl

def iterate (c : Term Γ B) (inc body next : Code r Γ) (p cap : ℕ) (f : Links)
    (fuel : ℕ) (s : Store Γ) : Result (Data r) :=
  returned (Run.bind (Run.repeatWhile (fun y => c.eval p f y)
    (body.exec p cap f) (inc.exec p cap f) fuel s) (next.exec p cap f)).2

theorem result_loop :
    (loop c inc body next).result p cap f s = iterate c inc body next p cap f cap s := rfl

theorem loop_false (hc : c.eval p f s = .ok false) (inc body next : Code r Γ) :
    iterate c inc body next p cap f fuel s = next.result p cap f s := by
  rw [iterate,Run.repeatWhile_false (fun y => c.eval p f y) _ _ (s := s) hc,Run.bind_next]
  rfl

theorem loop_return {x : Data r} (hc : c.eval p f s = .ok true)
    (hb : body.exec p cap f s = (y,.yield x)) (inc next : Code r Γ) :
    iterate c inc body next p cap f (fuel+1) s = .ok x := by
  rw [iterate,Run.repeatWhile_true (fun y => c.eval p f y) _ _ (s := s) hc,hb,Run.step_yield,Run.bind_yield]
  rfl

theorem loop_next (hc : c.eval p f s = .ok true)
    (hb : body.exec p cap f s = Run.pure y) (hi : inc.exec p cap f y = Run.pure z)
    (next : Code r Γ) :
    iterate c inc body next p cap f (fuel+1) s =
      iterate c inc body next p cap f fuel z := by
  rw [iterate,Run.repeatWhile_true (fun y => c.eval p f y) _ _ (s := s) hc,hb,Run.step_next,hi,Run.bind_next]
  rfl

end Code
end AtgCheck.Zig.Scalar
