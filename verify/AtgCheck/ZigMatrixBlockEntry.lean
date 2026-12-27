import AtgCheck.ZigMatrixBlocks

/-! Physical address arithmetic for a single Kronecker entry. Both
the product and the following addition fit because the corresponding
output dimension is representable. A failed coefficient product
prevents the store. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}
variable {l q : ℕ}

theorem block_checks (hm : Fits p (m*n)) (hi : i < m) (hl : l < n) :
    check p .ptr (i*n) = .ok (i*n) ∧ check p .ptr (i*n+l) = .ok (i*n+l) := by
  have hb := (Rect.address_lt hi hl).trans hm
  exact ⟨if_pos ((Nat.le_add_right (i*n) l).trans_lt hb),if_pos hb⟩

theorem block_entry_raw (fuel : ℕ) (f : Links K) (x y : K)
    (a : Ready p h g owner (d.rows*e.rows) (d.cols*e.cols) out)
    (hi : i < d.rows) (hj : j < d.cols) (hl : l < e.rows) (hq : q < e.cols) :
    let st := (y,q,l,x,j,i,out,d,owner,e,())
    blockEntry.exec p fuel (links p fuel f) (st,g) =
      Run.expect (st,g) (f.ops.mul x y) fun z =>
        Run.pure (st,g.put out.data (out.slot (i*e.rows+l) (j*e.cols+q)) z) := by
  have hr : Fits p (d.rows*e.rows) := a.rows ▸ a.shape.rows
  have hc : Fits p (d.cols*e.cols) := a.cols ▸ a.shape.cols
  obtain ⟨ri,rl⟩ := block_checks hr hi hl
  obtain ⟨cj,cq⟩ := block_checks hc hj hq
  have h₁ := (Rect.address_lt hi hl).trans_eq a.rows.symm
  have h₂ := (Rect.address_lt hj hq).trans_eq a.cols.symm
  simp only [blockEntry,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,Binary.eval,Unary.eval,
    Bin.eval,ri,rl,cj,cq,Family.Arithmetic.call,ops]
  cases f.ops.mul x y with
  | error => rfl
  | ok z =>
    simp only [ok_bind,pure,Except.pure,invoke_ok,store fuel f a.shape h₁ h₂,Control.accept_ok,
      Run.expect_ok]

theorem block_entry (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hi : i < d.rows) (hj : j < d.cols)
    (hl : l < e.rows) (hq : q < e.cols)
    (hx : rep x (X i j)) (hy : rep y (Y l q)) (b : Blocks p h owner d e out rep X Y i j l q g) :
    let st := (y,q,l,x,j,i,out,d,owner,e,())
    Stable true st (Blocks p h owner d e out rep X Y i j l (q+1))
      (BlockFailed p h owner d e out allow)
      (blockEntry.exec p fuel (links p fuel f) (st,g)) := by
  dsimp only
  rw [block_entry_raw fuel f x y b.ready hi hj hl hq]
  rcases classify errors (law.mul hx hy) with ⟨z,hz,rz⟩ | ⟨fault,hf,he⟩
  · rw [hz,Run.expect_ok]
    exact Stable.next (b.put hi hj hl hq rz)
  rw [hf,Run.expect_error]
  exact Stable.halt (Stopped.make b.ready he)

end Mtx
end AtgCheck.Zig.Dense
