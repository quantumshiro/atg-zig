import AtgCheck.ZigMatrixTransposeRow

/-! The actual two-loop transpose computes the transposed entry
relation for every valid rectangular input. The only possible
failure is allocation, because the transposed product still fits. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

def transposeWork : Code .mat Transpose :=
  .each false "i" (.range (.nat 0) (.unary .rows d₁)) transposeRow (.ret d₀)

theorem transpose_work (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (ready : Ready p h g owner d.cols d.rows out) :
    Clean h Family.Never (ResultOf p h owner d.cols d.rows (Elements rep (transposed X)))
      (transposeWork.run p fuel (links p fuel f) (out,d,owner,()) g) := by
  have base : CopiedColumns p h owner d out rep X 0 g :=
    Written.start ready (by intros; omega)
  have track : (Source.range (.nat 0) (.unary .rows d₁) : Source Transpose .word).eval
      p g (links p fuel f) (out,d,owner,()) = .ok (Track.start d.rows) := by
    simp only [Source.eval,Term.eval,Slot.get,Unary.eval,check_zero,ok_bind,Track.range_zero]
  have scan := Stable.one (fuel := fuel) (CopiedColumns p h owner d out rep X)
    (fun _ _ => False) _ transposeRow track (m := d.rows) rfl base
      (fun i hi _ inv => ⟨i,rfl,transpose_row fuel f hd hi inv⟩)
  rw [transposeWork,Code.run,Code.exec]
  apply returned_ok
  exact scan.map (fun _ hh => ⟨hh.1,hh.2.finish (fun _ _ _ hj => hj)⟩) (fun _ _ he => he)

def TransposeCorrect (proc : Method Alloc .mat) : Prop :=
  ∀ {K R : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (owner : ℕ)
    (rep : K → R → Prop) (X : ℕ → ℕ → R), Mat.Model p rep h d X →
    Produces p h owner d.cols d.rows Family.Never (Elements rep (transposed X))
      (proc.run p fuel (links p fuel f) (d,owner,()) h)

theorem transpose_body : transpose.body =
    Code.bind "out" false (.init false d₁ (.unary .cols d₀) (.unary .rows d₀)) transposeWork := rfl

theorem transpose_correct : TransposeCorrect transpose := by
  intro K R p fuel f h d owner rep X hd
  rw [Method.run,transpose_body]
  simp only [Code.run_bind,Call.eval,Term.eval,Unary.eval,Slot.get,ok_bind,pure,Except.pure,
    invoke_ok,allocate]
  apply launch owner hd.valid.cols hd.valid.rows f
  exact fun _ _ ready _ => transpose_work fuel f hd ready

theorem transpose_success (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (grant : h.accepts owner .element (d.cols*d.rows) = true) :
    let y := transpose.run p fuel (links p fuel f) (d,owner,()) h
    ∃ out, y.2 = .ok out ∧ Ready p h y.1 owner d.cols d.rows out ∧
      Mat.Model p rep y.1 out (transposed X) := by
  have size : Fits p (d.cols*d.rows) := by rw [Nat.mul_comm]; exact hd.valid.size
  obtain ⟨x,eq,ready,entries⟩ := (transpose_correct p fuel f h d owner rep X hd).complete size grant
  exact ⟨x,eq,ready,ready.shape,entries⟩

end Mtx
end AtgCheck.Zig.Dense
