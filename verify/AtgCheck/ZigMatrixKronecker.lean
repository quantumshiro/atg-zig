import AtgCheck.ZigMatrixBlockLoops

/-! Full source theorem for Matrix.kronecker. Both output dimensions
are checked individually before the allocator is consulted. This
matters when one factor has a zero row or column count. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}
variable {l q : ℕ}

def KroneckerCorrect (proc : Method Args .mat) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) (d e : Mat) (a : ℕ)
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Mat.Model p rep h d X → Mat.Model p rep h e Y →
    let out := proc.run p fuel (links p fuel f) (d,a,e,()) h
    if d.rows*e.rows < 2^p ∧ d.cols*e.cols < 2^p then
      Produces p h a (d.rows*e.rows) (d.cols*e.cols) allow (Elements rep (kron e.rows e.cols X Y)) out
    else out = (h,.error (.err .overflow))

theorem kronecker_body : kronecker.body =
    Code.bind "out" true (.init false d₁
      (.binary (.checked .mul) (.unary .rows d₀) (.unary .rows d₂))
      (.binary (.checked .mul) (.unary .cols d₀) (.unary .cols d₂))) blockWork := rfl

theorem kronecker_correct : KroneckerCorrect kronecker := by
  intro K R inst p fuel f h d e a allow rep X Y law errors hd he
  dsimp only
  rw [Method.run,kronecker_body]
  simp only [Code.run_bind,Call.eval,Term.eval,Unary.eval,Slot.get,ok_bind,Binary.eval,Checked.eval]
  by_cases hr : d.rows*e.rows < 2^p
  · have r : check p .ptr (d.rows*e.rows) (.err .overflow) = .ok (d.rows*e.rows) := if_pos hr
    rw [r,ok_bind]
    by_cases hc : d.cols*e.cols < 2^p
    · have c : check p .ptr (d.cols*e.cols) (.err .overflow) = .ok (d.cols*e.cols) := if_pos hc
      simp only [c,ok_bind,pure,Except.pure,invoke_ok,allocate,if_pos (And.intro hr hc)]
      apply launch a hr hc f
      exact fun _ _ ready _ => block_work fuel law errors hd he ready
    have c : check p .ptr (d.cols*e.cols) (.err .overflow) = .error (.err .overflow) := if_neg hc
    rw [c,if_neg (fun a => hc a.2)]
    rfl
  have r : check p .ptr (d.rows*e.rows) (.err .overflow) = .error (.err .overflow) := if_neg hr
  rw [r,if_neg (fun a => hr a.1)]
  rfl

end Mtx
end AtgCheck.Zig.Dense
