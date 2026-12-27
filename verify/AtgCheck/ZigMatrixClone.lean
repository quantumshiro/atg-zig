import AtgCheck.ZigMatrixCopy

/-! Cloning preserves the shape and all source cells, and the
successful result has its own disjoint allocation. This also gives
the concrete linked environment for all matrix loop programs. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def withCopy (p fuel : ℕ) (f : Links K) : Links K :=
  { withInit p fuel f with
    fromSlice := fun a m n v => fromSlice.run p fuel (withInit p fuel f) (a,m,n,v,()) }

theorem clone_run (p fuel : ℕ) (f : Links K) (h : Heap K) (d : Mat) (a : ℕ) :
    clone.run p fuel (withCopy p fuel f) (d,a,()) h =
      fromSlice.run p fuel (withInit p fuel f) (a,d.rows,d.cols,d.data,()) h := by
  rw [clone,Method.run,Code.run_tail]
  rfl

def CloneCorrect (proc : Method Alloc .mat) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (a : ℕ),
    d.Valid p h →
    let out := proc.run p fuel (withCopy p fuel f) (d,a,()) h
    out = request p h a d.rows d.cols
      (copied h a d.rows d.cols d.data f.ops.zero,.ok (blank h a d.rows d.cols)) ∧
    ∀ e, out.2 = .ok e → Ready p h out.1 a d.rows d.cols e ∧
      e.data.id ≠ d.data.id ∧ ∀ i < d.data.len, out.1.load e.data i = h.load d.data i

theorem clone_correct : CloneCorrect clone := by
  intro K p fuel f h d a hd
  rw [clone_run]
  have result := fromSlice_correct p fuel f h a d.rows d.cols d.data hd.rows hd.cols hd.live
  constructor
  · exact result.1.trans (by
      unfold imported
      rw [if_pos (show d.rows*d.cols < 2^p from hd.size),if_neg (not_not.mpr hd.length.symm)])
  intro e ho
  obtain ⟨ready,len,read⟩ := result.2 e ho
  exact ⟨ready,by rw [ready.fresh.id]; exact hd.id.ne',
    fun _ hi => read _ (hi.trans_eq len.symm)⟩

def links (p fuel : ℕ) (f : Links K) : Links K :=
  { withCopy p fuel f with clone := fun d a => clone.run p fuel (withCopy p fuel f) (d,a,()) }

theorem ops (p fuel : ℕ) (f : Links K) : (links p fuel f).ops = f.ops := rfl

theorem allocate (p fuel : ℕ) (f : Links K) (h : Heap K) (a m n : ℕ) :
    (links p fuel f).init a m n h = initialized p h a m n f.ops.zero :=
  linked_init p fuel f h a m n

theorem release (p fuel : ℕ) (f : Links K) (ho : h.owns d.allocator .element d.data) :
    (links p fuel f).deinit d h = (h.retire d.data,.ok ()) :=
  linked_deinit p fuel f ho

theorem window (fuel : ℕ) (f : Links K) (hd : d.Valid p h) (hi : i < d.rows) :
    (links p fuel f).row h d i = .ok (d.window i) :=
  (linked_row fuel f hd i).trans (if_pos hi)

theorem lookup (fuel : ℕ) (f : Links K) (hd : d.Valid p h)
    (hi : i < d.rows) (hj : j < d.cols) :
    (links p fuel f).get h d i j = h.load d.data (d.slot i j) :=
  linked_get fuel f hd hi hj

theorem store (fuel : ℕ) (f : Links K) (hd : d.Valid p h)
    (hi : i < d.rows) (hj : j < d.cols) (x : K) :
    (links p fuel f).set d i j x h = (h.put d.data (d.slot i j) x,.ok ()) :=
  linked_set fuel f hd hi hj x

end Mtx
end AtgCheck.Zig.Dense
