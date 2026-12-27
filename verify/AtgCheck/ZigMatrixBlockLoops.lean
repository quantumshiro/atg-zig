import AtgCheck.ZigMatrixBlockEntry

/-! Composition of the four Kronecker-product loops. Each level
translates the last inner prefix to the next outer prefix using
the mixed-radix equations. All earlier allocations are preserved. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}
variable {l q : ℕ}

theorem right_track (fuel : ℕ) (f : Links K) (he : e.Valid p g)
    (hl : l < e.rows) (out d : Mat) (owner i j : ℕ) (x : K) :
    (Source.values (.binary .row d₇ d₀) : Source Right .item).zip p g
      (links p fuel f) (l,x,j,i,out,d,owner,e,()) .counter =
      .ok ((Track.values (e.window l)).pair Track.counter (some e.cols)) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,ok_bind,Binary.eval,window fuel f he hl,
    pure,Except.pure,Track.zip_counter]
  rfl

theorem block_row (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (he : Mat.Model p rep h e Y)
    (hi : i < d.rows) (hj : j < d.cols) (hl : l < e.rows)
    (hx : rep x (X i j)) (b : Blocks p h owner d e out rep X Y i j l 0 g) :
    let st := (l,x,j,i,out,d,owner,e,())
    Stable true st (Blocks p h owner d e out rep X Y i j (l+1) 0)
      (BlockFailed p h owner d e out allow) (blockRow.exec p fuel (links p fuel f) (st,g)) := by
  have track := right_track fuel f (b.source he).valid hl out d owner i j x
  have scan := Stable.two (fuel := fuel) (Blocks p h owner d e out rep X Y i j l)
    (BlockFailed p h owner d e out allow) _ _ blockEntry track (m := e.cols) rfl b
  dsimp only
  rw [blockRow,Code.exec]
  apply Stable.finish (Γ := Right) (r := .mat) (s := (l,x,j,i,out,d,owner,e,()))
  refine Progress.map (scan ?_) (fun _ z => ⟨z.1,z.2.next_right_row⟩) (fun _ _ a => a)
  intro q hq _ inv
  obtain ⟨y,hy,ry⟩ := (inv.source he).window hl hq
  exact ⟨y,q,Track.indexed (t := Track.values (e.window l)) hy,
    block_entry fuel law errors hi hj hl hq hx ry inv⟩

theorem block_scale (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (he : Mat.Model p rep h e Y)
    (hi : i < d.rows) (hj : j < d.cols)
    (hx : rep x (X i j)) (b : Blocks p h owner d e out rep X Y i j 0 0 g) :
    let st := (x,j,i,out,d,owner,e,())
    Stable true st (Blocks p h owner d e out rep X Y i (j+1) 0 0)
      (BlockFailed p h owner d e out allow) (blockScale.exec p fuel (links p fuel f) (st,g)) := by
  have track : (Source.range (.nat 0) (.unary .rows d₆) : Source Left .word).eval p g
      (links p fuel f) (x,j,i,out,d,owner,e,()) = .ok (Track.start e.rows) := by
    simp only [Source.eval,Term.eval,Slot.get,Unary.eval,check_zero,ok_bind,Track.range_zero]
  have scan := Stable.one (fuel := fuel) (fun l => Blocks p h owner d e out rep X Y i j l 0)
    (BlockFailed p h owner d e out allow) _ blockRow track (m := e.rows) rfl b
    (fun l hl _ inv => ⟨l,rfl,block_row fuel law errors he hi hj hl hx inv⟩)
  dsimp only
  rw [blockScale,Code.exec]
  apply Stable.finish (Γ := Left) (r := .mat) (s := (x,j,i,out,d,owner,e,()))
  exact scan.map (fun _ z => ⟨z.1,z.2.next_left_col⟩) (fun _ _ a => a)

theorem left_row (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (hi : i < d.rows) (b : Blocks p h owner d e out rep X Y i 0 0 0 g) :
    Stable true (i,out,d,owner,e,()) (Blocks p h owner d e out rep X Y (i+1) 0 0 0)
      (BlockFailed p h owner d e out allow)
      (blocks.exec p fuel (links p fuel f) ((i,out,d,owner,e,()),g)) := by
  have track := factor_track fuel f (b.source hd).valid hi out e owner
  have scan := Stable.two (fuel := fuel) (fun j => Blocks p h owner d e out rep X Y i j 0 0)
    (BlockFailed p h owner d e out allow) _ _ blockScale track (m := d.cols) rfl b
  rw [blocks,Code.exec]
  apply Stable.finish (Γ := Head) (r := .mat) (s := (i,out,d,owner,e,()))
  refine Progress.map (scan ?_) (fun _ z => ⟨z.1,z.2.next_left_row⟩) (fun _ _ a => a)
  intro j hj _ inv
  obtain ⟨x,hx,rx⟩ := (inv.source hd).window hi hj
  exact ⟨x,j,Track.indexed (t := Track.values (d.window i)) hx,
    block_scale fuel law errors he hi hj rx inv⟩

def blockWork : Code .mat Out := .cleanup true (.deinit d₀) blockLoop

theorem block_work (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (ready : Ready p h g owner (d.rows*e.rows) (d.cols*e.cols) out) :
    Clean h allow (ResultOf p h owner (d.rows*e.rows) (d.cols*e.cols)
      (Elements rep (kron e.rows e.cols X Y)))
      (blockWork.run p fuel (links p fuel f) (out,d,owner,e,()) g) := by
  have track := row_track p (links p fuel f) g d e out owner
  have run := Stable.one (fuel := fuel) (fun i => Blocks p h owner d e out rep X Y i 0 0 0)
    (BlockFailed p h owner d e out allow) _ blocks track (m := d.rows) rfl (Blocks.start ready)
    (fun i hi _ inv => ⟨i,rfl,left_row fuel law errors hd he hi inv⟩)
  rw [blockWork,Code.run,Code.exec,blockLoop,Code.exec]
  apply cleanup
  exact run.map (fun _ z => ⟨z.1,z.2.complete⟩) (fun _ _ a => a)

end Mtx
end AtgCheck.Zig.Dense
