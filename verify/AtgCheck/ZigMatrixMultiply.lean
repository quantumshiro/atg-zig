import AtgCheck.ZigMatrixMultiplyLoop

/-! Checked semantics of Matrix.mul over any represented ring.
The successful result is the usual finite sum of products in the
specified order. A zero common dimension produces an all-zero
matrix. Every checked arithmetic error releases the partial output. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def MulCorrect (proc : Method Args .mat) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) (d e : Mat) (a : ℕ)
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Mat.Model p rep h d X → Mat.Model p rep h e Y →
    let out := proc.run p fuel (links p fuel f) (d,a,e,()) h
    if d.cols ≠ e.rows then out = (h,.error (.err .invalidShape))
    else Produces p h a d.rows e.cols allow (Elements rep (dot X Y d.cols)) out

theorem multiply_body : mul.body =
    Code.guard false (.binary (.cmp .ne) (.unary .cols d₀) (.unary .rows d₂)) (.err .invalidShape)
      (.bind "out" true (.init false d₁ (.unary .rows d₀) (.unary .cols d₂)) multiplication) := rfl

theorem mul_correct : MulCorrect mul := by
  intro K R inst p fuel f h d e a allow rep X Y law errors hd he
  dsimp only
  rw [Method.run,multiply_body,Code.run_guard_error]
  simp only [Term.eval,Slot.get,Unary.eval,Binary.eval,Cmp.eval,ok_bind,invoke_ok,decide_eq_true_eq]
  by_cases hm : d.cols ≠ e.rows
  · simp only [if_pos hm]
  simp only [if_neg hm,Code.run_bind,Call.eval,Term.eval,Unary.eval,Slot.get,ok_bind,
    pure,Except.pure,invoke_ok,allocate]
  apply launch a hd.valid.rows he.valid.cols f
  exact fun _ _ ready entries => multiply_work fuel law errors hd he (not_not.mp hm) ready entries

theorem multiply (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (inner : d.cols = e.rows) (owner : ℕ) :
    Produces p h owner d.rows e.cols allow (Elements rep (dot X Y d.cols))
      (mul.run p fuel (links p fuel f) (d,owner,e,()) h) := by
  have h := mul_correct p fuel f h d e owner allow rep X Y law errors hd he
  dsimp only at h
  rw [if_neg (not_not.mpr inner)] at h
  exact h

end Mtx
end AtgCheck.Zig.Dense
