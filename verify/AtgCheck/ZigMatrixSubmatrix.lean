import AtgCheck.ZigMatrixSelection

/-! Full submatrix execution. The zero-size and repeated-index
cases obey the same formula. Bounds errors take priority over
output size and allocator failures. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {xs ys : List ℕ}

def selectionLoop : Code .mat Selected :=
  .zip false "i" "ii" (.indices d₃) .counter selectRow (.ret d₀)

theorem selection_loop (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (hr : Bounded xs d.rows) (hc : Bounded ys d.cols)
    (hv : h.Words v xs) (hw : h.Words w ys) (ready : Ready p h g owner xs.length ys.length out) :
    Clean h Family.Never (ResultOf p h owner xs.length ys.length (Elements rep (selected X xs ys)))
      (selectionLoop.run p fuel (links p fuel f) (out,d,owner,v,w,()) g) := by
  have base : SelectedRows p h owner out rep X xs ys 0 g :=
    Written.start ready (by intros; omega)
  have track := indices_track (show (d₃ : Term Selected .indices).eval p g
    (links p fuel f) (out,d,owner,v,w,()) = .ok v from rfl)
  have scan := Stable.two (fuel := fuel) (SelectedRows p h owner out rep X xs ys)
    (fun _ _ => False) _ _ selectRow track (m := xs.length) (congrArg some hv.len) base
  rw [selectionLoop,Code.run,Code.exec]
  apply returned_ok
  refine Progress.map (scan ?_) ?_ (fun _ _ he => he)
  · intro i hi y inv
    have hx := picked_read (inv.indices hv) hi
    exact ⟨picked xs i,i,Track.indexed (t := Track.indices v) hx,
      select_row fuel f hd hr hc v hw hi inv⟩
  rintro z ⟨state,inv⟩
  exact ⟨state,inv.finish (fun _ _ hu _ => hu)⟩

theorem selection_body : selection =
    Code.bind "out" false (.init false d₁ (.unary .countIndices d₂) (.unary .countIndices d₃))
      selectionLoop := rfl

theorem selection_run (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (hr : Bounded xs d.rows) (hc : Bounded ys d.cols)
    (hv : h.Words v xs) (hw : h.Words w ys) (hm : Fits p xs.length) (hn : Fits p ys.length)
    (owner : ℕ) :
    Produces p h owner xs.length ys.length Family.Never (Elements rep (selected X xs ys))
      (selection.run p fuel (links p fuel f) (d,owner,v,w,()) h) := by
  rw [selection_body]
  simp only [Code.run_bind,Call.eval,Term.eval,Unary.eval,Slot.get,ok_bind,pure,Except.pure,
    invoke_ok,allocate,hv.len,hw.len]
  apply launch owner hm hn f
  exact fun _ _ ready _ => selection_loop fuel f hd hr hc hv hw ready

def SubmatrixCorrect (proc : Method Sub .mat) : Prop :=
  ∀ {K R : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (owner : ℕ)
    (v w : Span) (xs ys : List ℕ) (rep : K → R → Prop) (X : ℕ → ℕ → R),
    Mat.Model p rep h d X → h.Words v xs → h.Words w ys → Fits p xs.length → Fits p ys.length →
    let out := proc.run p fuel (links p fuel f) (d,owner,v,w,()) h
    (Bounded xs d.rows ∧ Bounded ys d.cols ∧
      Produces p h owner xs.length ys.length Family.Never (Elements rep (selected X xs ys)) out) ∨
    (¬ (Bounded xs d.rows ∧ Bounded ys d.cols) ∧ out = (h,.error (.err .invalidIndex)))

theorem submatrix_body : submatrix.body =
    Code.each false "i" (.indices d₂) (Bounds.guard (.unary .rows d₁))
    (Code.each false "j" (.indices d₃) (Bounds.guard (.unary .cols d₁)) selection) := rfl

theorem submatrix_correct : SubmatrixCorrect submatrix := by
  intro K R p fuel f h d owner v w xs ys rep X hd hv hw hm hn
  let st : Stack K Sub := (d,owner,v,w,())
  have rows := Bounds.result p fuel (links p fuel f) st
    (name := "i") (bound := .unary .rows d₁) (limit := d.rows) (fun _ => rfl)
    hv (source := d₂) rfl
  have cols := Bounds.result p fuel (links p fuel f) st
    (name := "j") (bound := .unary .cols d₁) (limit := d.cols) (fun _ => rfl)
    hw (source := d₃) rfl
  dsimp only
  rw [Method.run,submatrix_body,Code.run,Code.exec]
  rcases rows with ⟨hr,er⟩ | ⟨hr,er⟩
  · rw [er,Run.bind_next,Code.exec]
    rcases cols with ⟨hc,ec⟩ | ⟨hc,ec⟩
    · rw [ec,Run.bind_next]
      exact Or.inl ⟨hr,hc,selection_run fuel f hd hr hc hv hw hm hn owner⟩
    rw [ec,Run.bind_halt]
    exact Or.inr ⟨fun a => hc a.2,rfl⟩
  rw [er,Run.bind_halt]
  exact Or.inr ⟨fun a => hr a.1,rfl⟩

end Mtx
end AtgCheck.Zig.Dense
