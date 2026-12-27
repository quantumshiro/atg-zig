import AtgCheck.ZigMatrixIndexScan

/-! The selected rectangle can repeat or reorder any valid rows
and columns. Its entries are specified by the two input slices,
which remain live and unchanged throughout the nested traversal. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {xs ys : List ℕ}

def selected (X : ℕ → ℕ → R) (xs ys : List ℕ) (i j : ℕ) :=
  X (picked xs i) (picked ys j)

def SelectedRows (p : ℕ) (h : Heap K) (owner : ℕ) (out : Mat)
    (rep : K → R → Prop) (X : ℕ → ℕ → R) (xs ys : List ℕ) (i : ℕ) :=
  Written p h owner xs.length ys.length out rep (selected X xs ys) (fun u _ => u < i)

def SelectedRow (p : ℕ) (h : Heap K) (owner : ℕ) (out : Mat)
    (rep : K → R → Prop) (X : ℕ → ℕ → R) (xs ys : List ℕ) (i j : ℕ) :=
  Written p h owner xs.length ys.length out rep (selected X xs ys)
    (fun u v => u < i ∨ u = i ∧ v < j)

abbrev PickI : Env := ("i",Kind.word)::("ii",Kind.word)::Selected
abbrev PickJ : Env := ("j",Kind.word)::("jj",Kind.word)::PickI

def selectEntry : Code .mat PickJ := .write (.set d₄ d₃ d₁ (.get d₅ d₂ d₀)) .done

theorem select_step (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (hr : Bounded xs d.rows) (hc : Bounded ys d.cols) (hi : i < xs.length) (hj : j < ys.length)
    (inv : SelectedRow p h owner out rep X xs ys i j g) (v w : Span) :
    let st := (picked ys j,j,picked xs i,i,out,d,owner,v,w,())
    Stable true st (SelectedRow p h owner out rep X xs ys i (j+1)) (fun _ _ => False)
      (selectEntry.exec p fuel (links p fuel f) (st,g)) := by
  have a := inv.ready
  have h₁ := hr i hi
  have h₂ := hc j hj
  have h₃ := hi.trans_eq a.rows.symm
  have h₄ := hj.trans_eq a.cols.symm
  have source := inv.source hd
  obtain ⟨x,hx,rx⟩ := source.entries _ _ h₁ h₂
  simp only [selectEntry,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,pure,Except.pure,
    lookup fuel f source.valid h₁ h₂,hx,invoke_ok,store fuel f a.shape h₃ h₄,Control.accept_ok]
  apply Stable.next
  exact inv.put hi hj rx (by intros; omega)

theorem indices_track {x : Term Γ .indices} (hx : x.eval p h f s = .ok v) :
    (Source.indices x).zip p h f s .counter =
      .ok ((Track.indices v).pair Track.counter (some v.len)) := by
  simp only [Source.zip,Source.eval,hx,ok_bind,pure,Except.pure,Track.zip_counter]
  rfl

theorem select_row_body : selectRow =
    Code.zip true "j" "jj" (.indices d₆) .counter selectEntry .done := rfl

theorem select_row (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (hr : Bounded xs d.rows) (hc : Bounded ys d.cols)
    (v : Span) (hw : h.Words w ys) (hi : i < xs.length)
    (initial : SelectedRows p h owner out rep X xs ys i g) :
    let st := (picked xs i,i,out,d,owner,v,w,())
    Stable true st (SelectedRows p h owner out rep X xs ys (i+1)) (fun _ _ => False)
      (selectRow.exec p fuel (links p fuel f) (st,g)) := by
  let st := (picked xs i,i,out,d,owner,v,w,())
  have base : SelectedRow p h owner out rep X xs ys i 0 g :=
    initial.restrict (by intros; omega)
  have track := indices_track (show (d₆ : Term PickI .indices).eval p g (links p fuel f) st =
    .ok w from rfl)
  have scan := Stable.two (fuel := fuel) (SelectedRow p h owner out rep X xs ys i)
    (fun _ _ => False) _ _ selectEntry track (m := ys.length) (congrArg some hw.len) base
  rw [select_row_body]
  dsimp only
  rw [Code.exec]
  apply Stable.finish (Γ := PickI) (r := .mat) (s := st)
  refine Progress.map (scan ?_) ?_ (fun _ _ he => he)
  · intro j hj y inv
    have hy := picked_read (inv.indices hw) hj
    exact ⟨picked ys j,j,Track.indexed (t := Track.indices w) hy,
      select_step fuel f hd hr hc hi hj inv v w⟩
  rintro z ⟨state,inv⟩
  exact ⟨state,inv.restrict (by intros; omega)⟩

end Mtx
end AtgCheck.Zig.Dense
