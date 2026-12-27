import AtgCheck.ZigMatrixProducts

/-! Finite presentations of the transpose, row swap, submatrix
and clone operations. A selection is any function on finite
indices. No injectivity or monotonicity is required. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k l u t : ℕ} [Ring R]
variable {F : Table m n R}

theorem matrix_transpose (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F) (owner : ℕ) :
    Computes p h owner Family.Never rep F.transpose
      (transpose.run p fuel (links p fuel f) (d,owner,()) h) := by
  have q := transpose_correct p fuel f h d owner rep (coeff F) hd.model
  rw [hd.rows,hd.cols] at q
  exact Computes.lift q (fun i j => by simp [transposed])

def selectionMap (r : Fin k → Fin m) : List ℕ := List.ofFn (fun i => (r i).val)

theorem picked_selection (r : Fin k → Fin m) (i : Fin k) :
    picked (selectionMap r) i = (r i).val := by
  simp [picked,selectionMap,i.isLt]

theorem bounded_selection (r : Fin k → Fin m) : Bounded (selectionMap r) m := by
  intro i hi
  have hi' : i < k := by simpa [selectionMap] using hi
  rw [picked_selection r ⟨i,hi'⟩]
  exact (r ⟨i,hi'⟩).isLt

theorem matrix_submatrix (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (owner : ℕ) (rows : Fin k → Fin m) (cols : Fin l → Fin n)
    (hv : h.Words v (selectionMap rows)) (hw : h.Words w (selectionMap cols))
    (hr : Fits p k) (hc : Fits p l) :
    Computes p h owner Family.Never rep (F.submatrix rows cols)
      (submatrix.run p fuel (links p fuel f) (d,owner,v,w,()) h) := by
  have er : (selectionMap rows).length = k := List.length_ofFn
  have ec : (selectionMap cols).length = l := List.length_ofFn
  have q := submatrix_correct p fuel f h d owner v w _ _ rep (coeff F) hd.model hv hw
    (er.symm ▸ hr) (ec.symm ▸ hc)
  dsimp only at q
  rcases q with ⟨_,_,success⟩ | ⟨invalid,_⟩
  · rw [er,ec] at success
    exact Computes.lift success (fun i j => by simp [selected,picked_selection])
  rw [hd.rows,hd.cols] at invalid
  exact False.elim (invalid ⟨bounded_selection rows,bounded_selection cols⟩)

theorem swapped_index (i j r : Fin m) :
    (Equiv.swap i j r).val = Equiv.swap i.val j.val r.val := by
  by_cases a : r = i
  · subst r
    simp
  by_cases b : r = j
  · subst r
    simp
  have ha : r.val ≠ i.val := fun h => a (Fin.ext h)
  have hb : r.val ≠ j.val := fun h => b (Fin.ext h)
  rw [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem matrix_swap (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F) (i j : Fin m) :
    ∃ g, swapRows.run p fuel (links p fuel f) (d,i.val,j.val,()) h = (g,.ok ()) ∧
      Heap.Edit h g d.data ∧ Represents p rep g d (F.submatrix (Equiv.swap i j) id) := by
  obtain ⟨g,hg,edit,model⟩ := swapRows_correct p fuel f h d i j rep (coeff F) hd.model
    (i.isLt.trans_eq hd.rows.symm) (j.isLt.trans_eq hd.rows.symm)
  refine ⟨g,hg,edit,Represents.of_entries hd.rows hd.cols model.valid ?_⟩
  intro r c
  have e := model.entries r c (r.isLt.trans_eq hd.rows.symm) (c.isLt.trans_eq hd.cols.symm)
  rw [swapped,← swapped_index,coeff_fin] at e
  exact e

theorem matrix_clone (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (owner : ℕ) (ha : h.accepts owner .element (m*n) = true) :
    let y := clone.run p fuel (withCopy p fuel f) (d,owner,()) h
    ∃ out, y.2 = .ok out ∧ Represents p rep y.1 out F ∧
      h.Fresh y.1 owner .element out.data ∧ out.data.id ≠ d.data.id := by
  obtain ⟨raw,good⟩ := clone_correct p fuel f h d owner hd.model.valid
  have size := hd.model.valid.size
  unfold Fits at size
  rw [← hd.rows,← hd.cols] at ha
  rw [request,if_pos size,if_pos ha] at raw
  have eq := congrArg Prod.snd raw
  obtain ⟨ready,ne,reads⟩ := good _ eq
  refine ⟨_,eq,?_,ready.fresh,ne⟩
  apply Represents.of_entries (ready.rows.trans hd.rows) (ready.cols.trans hd.cols) ready.shape
  intro i j
  have hi := i.isLt.trans_eq hd.rows.symm
  have hj := j.isLt.trans_eq hd.cols.symm
  apply Cell.move (hd.entry i j)
  simpa only [Mat.slot,ready.cols] using reads _ (hd.model.valid.bound hi hj)

end Mtx
end AtgCheck.Zig.Dense
