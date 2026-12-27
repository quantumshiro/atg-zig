import AtgCheck.ZigMatrixReindex

/-! The boundary between finite matrices and the physical scalar
slice, including construction, reads and writes. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k l u t : ℕ} [Ring R]
variable {F : Table m n R}

structure Encoded (rep : K → R → Prop) (h : Heap K) (v : Span) (A : Table m n R) : Prop where
  live : h.valid .element v = true
  count : v.len = m*n
  cell : ∀ i : Fin m, ∀ j : Fin n, Cell rep h v (i.val*n+j.val) (A i j)

theorem encoded (hd : Represents p rep h d F) : Encoded rep h d.data F := by
  refine ⟨hd.model.valid.live,?_,?_⟩
  · rw [hd.model.valid.length,hd.rows,hd.cols]
  intro i j
  have a := hd.entry i j
  unfold Mat.Entry Mat.slot at a
  rw [hd.cols] at a
  exact a

theorem matrix_from_slice (fuel : ℕ) (f : Links K) (hv : Encoded rep h v F) (owner : ℕ)
    (hm : Fits p m) (hn : Fits p n) :
    Computes p h owner Family.Never rep F
      (fromSlice.run p fuel (withInit p fuel f) (owner,m,n,v,()) h) := by
  obtain ⟨eq,cert⟩ := fromSlice_correct p fuel f h owner m n v hm hn hv.live
  unfold Computes Produces
  unfold imported request at eq
  simp only [if_neg (not_not.mpr hv.count.symm)] at eq
  split_ifs at eq ⊢
  · have ok := congrArg Prod.snd eq
    obtain ⟨ready,_,reads⟩ := cert _ ok
    have model : Represents p rep
        (fromSlice.run p fuel (withInit p fuel f) (owner,m,n,v,()) h).1
        (blank h owner m n) F := by
      apply Represents.of_entries ready.rows ready.cols ready.shape
      intro i j
      exact Cell.move (hv.cell i j) (reads _ (Rect.address_lt i.isLt j.isLt))
    unfold Clean
    rw [show (fromSlice.run p fuel (withInit p fuel f) (owner,m,n,v,()) h).2 =
      .ok (blank h owner m n) from ok]
    exact And.intro ready model.model.entries
  · exact eq
  exact eq

theorem matrix_init (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (h : Heap K) (owner : ℕ) (hm : Fits p m) (hn : Fits p n) :
    Computes p h owner Family.Never rep (0 : Table m n R)
      (init.run p fuel f (owner,m,n,()) h) := by
  rw [init_run]
  unfold Computes Produces initialized request
  split_ifs
  · rename_i size _
    have ready := prepare h owner hm hn size f.ops.zero
    have e := init_value _ _ _ (initialized_entries h owner m n f.ops.zero) law.zero
    refine And.intro ready (Mat.Entries.congr e ?_)
    intro i j hi hj
    rw [coeff_eq (0 : Table m n R) (show i < m from hi) (show j < n from hj)]
    rfl
  · rfl
  rfl

theorem matrix_get (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (i : Fin m) (j : Fin n) :
    ∃ x, get.run p fuel (withRow p fuel f) (d,i.val,j.val,()) h = (h,.ok x) ∧ rep x (F i j) := by
  obtain ⟨x,hx,rx⟩ := hd.entry i j
  refine ⟨x,?_,rx⟩
  rw [get_correct p fuel f h d i j hd.model.valid,readResult,
    if_pos ⟨i.isLt.trans_eq hd.rows.symm,j.isLt.trans_eq hd.cols.symm⟩,hx]

def changed (F : Table m n R) (i : Fin m) (j : Fin n) (a : R) : Table m n R :=
  Matrix.of (fun r c => if r = i ∧ c = j then a else F r c)

theorem matrix_set (fuel : ℕ) (f : Links K) (hd : Represents p rep h d F)
    (i : Fin m) (j : Fin n) {x : K} {a : R} (hx : rep x a) :
    ∃ g, set.run p fuel (withRow p fuel f) (d,i.val,j.val,x,()) h = (g,.ok ()) ∧
      Heap.Edit h g d.data ∧ Represents p rep g d (changed F i j a) := by
  have hi := i.isLt.trans_eq hd.rows.symm
  have hj := j.isLt.trans_eq hd.cols.symm
  rw [set_correct p fuel f h d i j x hd.model.valid,writeResult,if_pos ⟨hi,hj⟩]
  refine ⟨_,rfl,Heap.Edit.put h (hd.model.valid.bound hi hj) x,hd.rows,hd.cols,
    hd.model.valid.put _ _ _,?_⟩
  apply Mat.Entries.put hd.model.entries hd.model.valid hi hj
  · simpa [changed] using hx
  intro u v hu hv hne
  have r := hu.trans_eq hd.rows
  have c := hv.trans_eq hd.cols
  rw [coeff_eq _ r c,coeff_eq _ r c,changed,Matrix.of_apply,if_neg]
  exact fun h => hne ⟨congrArg Fin.val h.1,congrArg Fin.val h.2⟩

end Mtx
end AtgCheck.Zig.Dense
