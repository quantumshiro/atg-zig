import AtgCheck.ZigMatrixMultiplyTerm

/-! The remaining two loops of Matrix.mul. The source's common
dimension visits left entries in row order and completes one
output row at a time. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

theorem factor_track (fuel : ℕ) (f : Links K) (hd : d.Valid p g) (hi : i < d.rows)
    (out e : Mat) (owner : ℕ) :
    (Source.values (.binary .row d₂ d₀) : Source Head .item).zip p g
      (links p fuel f) (i,out,d,owner,e,()) .counter =
      .ok ((Track.values (d.window i)).pair Track.counter (some d.cols)) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,ok_bind,Binary.eval,window fuel f hd hi,
    pure,Except.pure,Track.zip_counter]
  rfl

theorem row_track (p : ℕ) (f : Links K) (g : Heap K) (d e out : Mat) (owner : ℕ) :
    (Source.range (.nat 0) (.unary .rows d₁) : Source Out .word).eval
      p g f (out,d,owner,e,()) = .ok (Track.start d.rows) := by
  simp only [Source.eval,Term.eval,Slot.get,Unary.eval,check_zero,ok_bind,Track.range_zero]

theorem multiply_row (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (inner : d.cols = e.rows) (hi : i < d.rows)
    (initial : Rows p h owner d e out rep X Y i g) :
    Stable true (i,out,d,owner,e,()) (Rows p h owner d e out rep X Y (i+1))
      (Failed p h owner d e out allow)
      (multiplyRow.exec p fuel (links p fuel f) ((i,out,d,owner,e,()),g)) := by
  have track := factor_track fuel f (ready_transfer initial.1 hd).valid hi out e owner
  have scan := Stable.two (fuel := fuel) (Row p h owner d e out rep X Y i)
    (Failed p h owner d e out allow) _ _ multiplyEntry track (m := d.cols) rfl (start_row initial)
  rw [multiplyRow,Code.exec]
  apply Stable.finish (Γ := Head) (r := .mat) (s := (i,out,d,owner,e,()))
  refine Progress.map (scan ?_) (fun _ h => ⟨h.1,finish_row h.2⟩) (fun _ _ he => he)
  intro k hk y inv
  obtain ⟨v,hv,rv⟩ := (ready_transfer inv.1 hd).window hi hk
  exact ⟨v,k,Track.indexed (t := Track.values (d.window i)) hv,
    multiply_entry fuel law errors hi (hk.trans_eq inner) he rv inv⟩

def multiplication : Code .mat Out := .cleanup true (.deinit d₀) multiplyLoop

theorem multiply_work (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y)
    (inner : d.cols = e.rows) (ready : Ready p h g owner d.rows e.cols out)
    (entries : Mat.Entries Eq g out (fun _ _ => f.ops.zero)) :
    Clean h allow (ResultOf p h owner d.rows e.cols (Elements rep (dot X Y d.cols)))
      (multiplication.run p fuel (links p fuel f) (out,d,owner,e,()) g) := by
  have zeros := init_value g out f.ops.zero entries law.zero
  have initial : Rows p h owner d e out rep X Y 0 g :=
    ⟨ready,zeros.congr (by intros; simp [finished])⟩
  have track := row_track p (links p fuel f) g d e out owner
  have run := Stable.one (fuel := fuel) (Rows p h owner d e out rep X Y)
    (Failed p h owner d e out allow) _ multiplyRow track (m := d.rows) rfl initial
    (fun i hi _ inv => ⟨i,rfl,multiply_row fuel law errors hd he inner hi inv⟩)
  rw [multiplication,Code.run,Code.exec,multiplyLoop,Code.exec]
  apply cleanup
  refine run.map ?_ (fun _ _ he => he)
  rintro z ⟨state,final⟩
  exact ⟨state,final.congr (fun _ _ hi _ => by simp [finished,hi])⟩

end Mtx
end AtgCheck.Zig.Dense
