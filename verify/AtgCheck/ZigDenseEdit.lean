import AtgCheck.ZigMatrixModel

/-! In-place updates have a stronger frame rule than fresh allocation.
An edit can change only scalar slots of a specified live window.
All allocation metadata, all index and flag slots, and the scalar
slots outside that window remain unchanged. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {d e : Mat} {u l : ℕ} {x : K}
variable {rep : K → R → Prop} {a b : R} {X Y : ℕ → ℕ → R} {g : Heap K}

namespace Heap

structure Edit (h g : Heap K) (v : Span) : Prop where
  next : g.next = h.next
  grant : g.grant = h.grant
  table : g.table = h.table
  words : g.words = h.words
  flags : g.flags = h.flags
  data : ∀ id j, ¬ (id = v.id ∧ v.start ≤ j ∧ j < v.start+v.len) → g.data id j = h.data id j

namespace Edit

theorem refl (h : Heap K) (v : Span) : Edit h h v :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩

theorem trans (a : Edit h g v) (b : Edit g h' v) : Edit h h' v :=
  ⟨b.next.trans a.next,b.grant.trans a.grant,b.table.trans a.table,b.words.trans a.words,
    b.flags.trans a.flags,fun i j hi => (b.data i j hi).trans (a.data i j hi)⟩

theorem put (h : Heap K) (hi : i < v.len) (x : K) : Edit h (h.put v i x) v := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro id j outside
  rw [cell_put,if_neg]
  exact fun e => outside ⟨e.1,by omega,by omega⟩

theorem overwrite (h : Heap K) (v : Span) (f : ℕ → Option K) : Edit h (h.overwrite v f) v :=
  ⟨rfl,rfl,rfl,rfl,rfl,by intros; rw [cell_overwrite,if_neg (by assumption)]⟩

theorem keeps (a : Edit h g v) : Keeps v.id h g := by
  refine ⟨a.next.ge,a.grant,?_⟩
  intro i hi
  refine ⟨congrFun a.table i,?_,congrFun a.words i,congrFun a.flags i⟩
  exact funext (fun j => a.data _ j (fun e => hi.ne e.1))

theorem valid (a : Edit h g v) (w : Span) (k : Medium) : g.valid k w = h.valid k w := by
  rw [Heap.valid,Heap.valid,a.table,a.next]

theorem preserves (a : Edit h g v) (hw : h.valid .element w = true)
    (hs : v.separate w) (i : ℕ) : g.load w i = h.load w i := by
  rw [load,load,a.valid w _,hw]
  by_cases hi : i < w.len
  · have hd : ¬ (w.id = v.id ∧ v.start ≤ w.start+i ∧ w.start+i < v.start+v.len) := by
      unfold Span.separate at hs
      omega
    rw [a.data w.id _ hd]
  simp [hi]

theorem owns (a : Edit h g v) (hw : h.owns owner .element w) : g.owns owner .element w := by
  rw [Heap.owns,a.next,a.table]
  exact hw

theorem matrix (a : Edit h g v) (hd : Mat.Valid p h d) : Mat.Valid p g d :=
  ⟨hd.rows,hd.cols,hd.size,hd.length,(a.valid _ _).trans hd.live⟩

theorem model (a : Edit h g v) (hd : Mat.Model p rep h d X) (hs : v.separate d.data) :
    Mat.Model p rep g d X :=
  ⟨a.matrix hd.valid,fun i j hi hj => Cell.move (hd.entries i j hi hj)
    (a.preserves hd.valid.live hs _)⟩

end Edit
end Heap
end AtgCheck.Zig.Dense
