import AtgCheck.ZigMatrixAddStep

/-! Shape mismatch causes no allocation. Matching shapes produce
the entrywise sum, or an allowed error with all caller data intact.
The proof includes the actual errdefer path after a partial sum. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def additionWork : Code .mat Out := .cleanup true (.deinit d₀) sumLoop

theorem sum_result (hd : d.Valid p h) (inv : SumInv p h owner d out rep X Y d.data.len g) :
    ResultOf p h owner d.rows d.cols (Elements rep (added X Y)) g out := by
  refine ⟨inv.1,inv.2.entries inv.1.shape (inv.1.size.trans hd.length.symm) ?_⟩
  intro i j _ hj
  have hc := hj.trans_eq inv.1.cols
  simp only [flat,Mat.slot,inv.1.cols,Rect.quotient i hc,Rect.remainder i hc]

theorem add_work (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops) (errors : CheckedErrors allow)
    (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (hr : d.rows = e.rows) (hc : d.cols = e.cols) (ready : Ready p h g owner d.rows d.cols out) :
    Clean h allow (ResultOf p h owner d.rows d.cols (Elements rep (added X Y)))
      (additionWork.run p fuel (links p fuel f) (out,d,owner,e,()) g) := by
  have hl : d.data.len = e.data.len := by rw [hd.valid.length,he.valid.length,hr,hc]
  have track := sum_track p (links p fuel f) g d e out owner hl.symm
    (ready.size.trans hd.valid.length.symm)
  have start : SumInv p h owner d out rep X Y 0 g := ⟨ready,Prefix.empty _ _ _ _⟩
  have run := Stable.three (fuel := fuel) (SumInv p h owner d out rep X Y)
    (Stopped p h owner d.rows d.cols out allow) _ _ _ sumStore track (m := d.data.len) rfl
    start (fun _ hk _ inv => sum_step fuel law errors hd he hc hl hk inv)
  rw [additionWork,Code.run,Code.exec,sumLoop,Code.exec]
  apply cleanup
  exact run.map (fun _ h => ⟨h.1,sum_result hd.valid h.2⟩) (fun _ _ h => h)

def AddCorrect (proc : Method Args .mat) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) (d e : Mat) (a : ℕ)
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Mat.Model p rep h d X → Mat.Model p rep h e Y →
    let out := proc.run p fuel (links p fuel f) (d,a,e,()) h
    if d.rows ≠ e.rows ∨ d.cols ≠ e.cols then out = (h,.error (.err .invalidShape))
    else Produces p h a d.rows d.cols allow (Elements rep (added X Y)) out

theorem add_body : add.body =
    Code.guard false (mismatch d₀ d₂) (.err .invalidShape)
      (.bind "out" true (.init false d₁ (.unary .rows d₀) (.unary .cols d₀)) additionWork) := rfl

theorem test_shape (p : ℕ) (f : Links K) (h : Heap K) (d e : Mat) (a : ℕ) :
    (mismatch d₀ d₂ : Term Args .boolean).eval p h f (d,a,e,()) =
      .ok (decide (d.rows ≠ e.rows ∨ d.cols ≠ e.cols)) := by
  by_cases hr : d.rows = e.rows <;>
    simp [mismatch,Term.eval,Slot.get,Unary.eval,Binary.eval,ok_bind,Cmp.eval,hr]
  rfl

theorem add_correct : AddCorrect add := by
  intro K R inst p fuel f h d e a allow rep X Y law errors hd he
  dsimp only
  rw [Method.run,add_body,Code.run_guard_error,test_shape,invoke_ok]
  by_cases hm : d.rows ≠ e.rows ∨ d.cols ≠ e.cols
  · simp only [decide_eq_true_eq,hm,if_true]
  simp only [decide_eq_true_eq,hm,if_false,Code.run_bind,Call.eval,Term.eval,Unary.eval,
    Slot.get,ok_bind,pure,Except.pure,invoke_ok,allocate]
  push Not at hm
  apply launch a hd.valid.rows hd.valid.cols f
  exact fun _ _ ready _ => add_work fuel law errors hd he hm.1 hm.2 ready

end Mtx
end AtgCheck.Zig.Dense
