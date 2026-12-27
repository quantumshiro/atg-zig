import AtgCheck.ZigMatrixWritten

/-! One row of the transpose loop. Reading a row uses the linked
row method. Each write uses the linked set method and extends the
completed prefix of the transposed column. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

def transposed (X : ℕ → ℕ → R) (i j : ℕ) := X j i

def CopiedColumns (p : ℕ) (h : Heap K) (owner : ℕ) (d out : Mat)
    (rep : K → R → Prop) (X : ℕ → ℕ → R) (i : ℕ) :=
  Written p h owner d.cols d.rows out rep (transposed X) (fun _ j => j < i)

def CopyColumn (p : ℕ) (h : Heap K) (owner : ℕ) (d out : Mat)
    (rep : K → R → Prop) (X : ℕ → ℕ → R) (i j : ℕ) :=
  Written p h owner d.cols d.rows out rep (transposed X) (fun u v => v < i ∨ v = i ∧ u < j)

abbrev TransposeI : Env := ("i",Kind.word)::Transpose
abbrev TransposeJ : Env := ("x",Kind.item)::("j",Kind.word)::TransposeI

def transposeEntry : Code .mat TransposeJ := .write (.set d₃ d₁ d₂ d₀) .done

theorem transpose_step (fuel : ℕ) (f : Links K) (hi : i < d.rows) (hj : j < d.cols)
    (inv : CopyColumn p h owner d out rep X i j g) {x : K} (hx : rep x (X i j)) :
    Stable true (x,j,i,out,d,owner,()) (CopyColumn p h owner d out rep X i (j+1))
      (fun _ _ => False) (transposeEntry.exec p fuel (links p fuel f) ((x,j,i,out,d,owner,()),g)) := by
  have a := inv.ready
  have hr : j < out.rows := hj.trans_eq a.rows.symm
  have hc : i < out.cols := hi.trans_eq a.cols.symm
  simp only [transposeEntry,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,pure,Except.pure,
    invoke_ok,store fuel f a.shape hr hc,Control.accept_ok]
  apply Stable.next
  exact inv.put hj hi hx (by intros; omega)

theorem transpose_track (fuel : ℕ) (f : Links K) (hd : d.Valid p g) (hi : i < d.rows)
    (out : Mat) (owner : ℕ) :
    (Source.values (.binary .row d₂ d₀) : Source TransposeI .item).zip p g
      (links p fuel f) (i,out,d,owner,()) .counter =
      .ok ((Track.values (d.window i)).pair Track.counter (some d.cols)) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,ok_bind,Binary.eval,window fuel f hd hi,
    pure,Except.pure,Track.zip_counter]
  rfl

theorem transpose_row_body : transposeRow =
    Code.zip true "x" "j" (.values (.binary .row d₂ d₀)) .counter transposeEntry .done := rfl

theorem transpose_row (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X) (hi : i < d.rows)
    (initial : CopiedColumns p h owner d out rep X i g) :
    Stable true (i,out,d,owner,()) (CopiedColumns p h owner d out rep X (i+1))
      (fun _ _ => False) (transposeRow.exec p fuel (links p fuel f) ((i,out,d,owner,()),g)) := by
  have base : CopyColumn p h owner d out rep X i 0 g :=
    initial.restrict (by intros; omega)
  have track := transpose_track fuel f (initial.source hd).valid hi out owner
  have scan := Stable.two (fuel := fuel) (CopyColumn p h owner d out rep X i)
    (fun _ _ => False) _ _ transposeEntry track (m := d.cols) rfl base
  rw [transpose_row_body,Code.exec]
  apply Stable.finish (Γ := TransposeI) (r := .mat) (s := (i,out,d,owner,()))
  refine Progress.map (scan ?_) ?_ (fun _ _ he => he)
  · intro j hj y inv
    obtain ⟨x,hx,rx⟩ := (inv.source hd).window hi hj
    exact ⟨x,j,Track.indexed (t := Track.values (d.window i)) hx,
      transpose_step fuel f hi hj inv rx⟩
  rintro z ⟨state,w⟩
  exact ⟨state,w.restrict (by intros; omega)⟩

end Mtx
end AtgCheck.Zig.Dense
