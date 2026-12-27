import AtgCheck.ZigMatrixPartial

/-! One multiply-add in an output row. Both operands and the current
accumulator have valid mathematical meanings. An arithmetic error
in either operation leaves that cell untouched. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def mac (ops : Family.API K) (z x y : K) := ops.mul x y >>= ops.add z

theorem mac_good (law : Family.ExactOps p allow rep f.ops) {a b c : R}
    (hz : rep z c) (hx : rep x a) (hy : rep y b) :
    Family.Good allow rep (mac f.ops z x y) (c+a*b) :=
  (law.mul hx hy).bind (fun _ hu => law.add hz hu)

theorem accumulate_raw (p fuel : ℕ) (f : Links K) (d e : Mat) (owner k : ℕ)
    (x y : K) (hz : g.load (out.window i) j = .ok z) :
    let ptr := Address.mk (out.window i) j
    let st := (y,ptr,x,k,i,out,d,owner,e,())
    accumulate.exec p fuel f (st,g) =
      Run.expect (st,g) (mac f.ops z x y) fun a =>
        Control.accept st (g.store (out.window i) j a) fun _ => Run.pure := by
  simp only [accumulate,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,Unary.eval,hz,
    Binary.eval,Family.Arithmetic.call,mac]
  cases f.ops.mul x y with
  | error => rfl
  | ok u =>
    rw [ok_bind]
    cases f.ops.add z u <;> rfl

abbrev Failed (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat) (allow : Stop → Prop) :=
  Stopped p h owner d.rows e.cols out allow

theorem accumulate_step (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hi : i < d.rows) (hj : j < e.cols)
    (hx : rep x (X i k)) (hy : rep y (Y k j))
    (s : Terms p h owner d e out rep X Y i k j g) :
    let st := (y,Address.mk (out.window i) j,x,k,i,out,d,owner,e,())
    Stable true st (Terms p h owner d e out rep X Y i k (j+1))
      (Failed p h owner d e out allow)
      (accumulate.exec p fuel (links p fuel f) (st,g)) := by
  have hr := hi.trans_eq s.1.rows.symm
  have hc := hj.trans_eq s.1.cols.symm
  obtain ⟨z,hz,rz⟩ := current_dot s hi hj
  have hw := (s.1.shape.load_window hr hc).trans hz
  dsimp only
  rw [accumulate_raw _ _ _ _ _ _ _ _ _ hw,ops]
  rcases classify errors (mac_good law rz hx hy) with ⟨v,hv,rv⟩ | ⟨fault,hf,he⟩
  · rw [hv,Run.expect_ok,s.1.shape.store_window hr hc,Control.accept_ok]
    exact Stable.next (next_dot s hi hj rv)
  rw [hf,Run.expect_error]
  exact Stable.halt (Stopped.make s.1 he)

end Mtx
end AtgCheck.Zig.Dense
