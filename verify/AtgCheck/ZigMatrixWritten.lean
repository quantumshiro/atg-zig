import AtgCheck.ZigMatrixFinish

/-! Partial correctness of a scatter loop. An invariant records
which output coordinates have already received their final values.
The next write extends that region without disturbing earlier cells. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

structure Written (p : ℕ) (h : Heap K) (owner m n : ℕ) (out : Mat)
    (rep : K → R → Prop) (X : ℕ → ℕ → R) (done : ℕ → ℕ → Prop) (g : Heap K) : Prop where
  ready : Ready p h g owner m n out
  entries : ∀ i j, i < m → j < n → done i j → Mat.Entry rep g out i j (X i j)

namespace Written
variable {done next : ℕ → ℕ → Prop} {x : K}

theorem start (ready : Ready p h g owner m n out) (empty : ∀ i j, i < m → j < n → ¬ done i j) :
    Written p h owner m n out rep X done g :=
  ⟨ready,fun i j hi hj h => (empty i j hi hj h).elim⟩

theorem restrict (w : Written p h owner m n out rep X done g)
    (incl : ∀ i j, i < m → j < n → next i j → done i j) :
    Written p h owner m n out rep X next g :=
  ⟨w.ready,fun i j hi hj h => w.entries i j hi hj (incl i j hi hj h)⟩

theorem finish (w : Written p h owner m n out rep X done g)
    (all : ∀ i j, i < m → j < n → done i j) :
    ResultOf p h owner m n (Elements rep X) g out := by
  refine ⟨w.ready,?_⟩
  intro i j hi hj
  have hr := hi.trans_eq w.ready.rows
  have hc := hj.trans_eq w.ready.cols
  exact w.entries i j hr hc (all i j hr hc)

theorem put (w : Written p h owner m n out rep X done g) (hi : i < m) (hj : j < n)
    (hx : rep x (X i j))
    (extend : ∀ u v, u < m → v < n → next u v → ¬ (u = i ∧ v = j) → done u v) :
    Written p h owner m n out rep X next (g.put out.data (out.slot i j) x) := by
  refine ⟨w.ready.put _ _,?_⟩
  intro u v hu hv hn
  have hc := hj.trans_eq w.ready.cols.symm
  by_cases same : u = i ∧ v = j
  · rcases same with ⟨rfl,rfl⟩
    exact Mat.Entry.at_put w.ready.shape (hi.trans_eq w.ready.rows.symm) hc hx
  exact (w.entries u v hu hv (extend u v hu hv hn same)).away hc
    (hv.trans_eq w.ready.cols.symm) same x

theorem source (w : Written p h owner m n out rep X done g)
    (hd : Mat.Model p rep h d Y) : Mat.Model p rep g d Y := hd.transfer w.ready.fresh.keeps

theorem indices (w : Written p h owner m n out rep X done g)
    {v : Span} {xs : List ℕ} (hw : h.Words v xs) : g.Words v xs :=
  hw.transfer w.ready.fresh.keeps (Heap.valid_id hw.valid)

end Written
end Mtx
end AtgCheck.Zig.Dense
