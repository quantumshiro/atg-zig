import AtgCheck.ZigTensorModel

/-! An owned tensor returned to its caller has two distinct blocks.
Internal temporary storage is permitted but must be gone when the
call returns. In particular, the allocation frontier may advance
by more than two. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

structure Ready (p : ℕ) (h g : Heap K) (owner : ℕ) (ds : List ℕ) (d : Tensor) : Prop where
  valid : d.Valid p g ds
  allocated : d.allocator = owner
  dims : g.owns owner .index d.dims
  data : g.owns owner .element d.data
  left : h.next ≤ d.dims.id
  right : h.next ≤ d.data.id
  frame : h.Returns g (fun i => i = d.dims.id ∨ i = d.data.id)

namespace Ready

theorem keeps (a : Ready p h g owner ds d) : Heap.Keeps h.next h g := a.frame.keeps

theorem ne (a : Ready p h g owner ds d) : d.dims.id ≠ d.data.id :=
  a.dims.distinct a.data (by decide)

theorem restored (a : Ready p h g owner ds d) :
    h.Restored ((g.retire d.dims).retire d.data) := by
  apply ((a.frame.retire a.left).retire a.right).restored
  rintro _ ⟨⟨e,hl⟩,hr⟩
  exact e.elim hl hr

theorem replace (a : Ready p h g owner ds d) (f : ℕ → Option K) :
    Ready p h (g.replace d.data.id f) owner ds d :=
  ⟨a.valid.replace _ _,a.allocated,a.dims,a.data,a.left,a.right,a.frame.replace a.right _⟩

theorem put (a : Ready p h g owner ds d) (i : ℕ) (x : K) :
    Ready p h (g.put d.data i x) owner ds d := a.replace _

theorem overwrite (a : Ready p h g owner ds d) (f : ℕ → Option K) :
    Ready p h (g.overwrite d.data f) owner ds d := a.replace _

theorem protect (a : Ready p h g owner ds d) (k : g.Restored h') :
    Ready p h h' owner ds d :=
  ⟨a.valid.transfer k.keeps,a.allocated,k.keeps.owns a.valid.dims_id a.dims,
    k.keeps.owns a.valid.id a.data,a.left,a.right,a.frame.post k⟩

theorem pre (a : Ready p h' g owner ds d) (k : h.Restored h') :
    Ready p h g owner ds d :=
  ⟨a.valid,a.allocated,a.dims,a.data,k.keeps.next.trans a.left,k.keeps.next.trans a.right,
    a.frame.pre k⟩

theorem retire {k : Medium} {o : ℕ} (a : Ready p h' g owner ds d) (t : h.Fresh h' o k v) :
    Ready p h (g.retire v) owner ds d := by
  have lv := t.owns.1
  have nl : d.dims.id ≠ v.id := (lv.trans_le a.left).ne'
  have nr : d.data.id ≠ v.id := (lv.trans_le a.right).ne'
  have frm := (t.returns.seq a.frame).retire t.id.ge
  refine ⟨⟨a.valid.shape,a.valid.dims.retire nl,Heap.valid_other a.valid.live nr,a.valid.len⟩,
    a.allocated,a.dims.retire nl,a.data.retire nr,t.keeps.next.trans a.left,
    t.keeps.next.trans a.right,frm.map ?_⟩
  rintro _ ⟨e,ne⟩
  exact e.resolve_left ne

theorem retire_old {prior : ℕ} (a : Ready p h' g owner ds d) (t : Ready p h h' prior es e) :
    Ready p h ((g.retire e.dims).retire e.data) owner ds d := by
  have la := (t.dims.1.trans_le a.left).ne'
  have lb := (t.data.1.trans_le a.left).ne'
  have ra := (t.dims.1.trans_le a.right).ne'
  have rb := (t.data.1.trans_le a.right).ne'
  have frm := ((t.frame.seq a.frame).retire t.left).retire t.right
  refine ⟨⟨a.valid.shape,(a.valid.dims.retire la).retire lb,
    Heap.valid_other (Heap.valid_other a.valid.live ra) rb,a.valid.len⟩,a.allocated,
    (a.dims.retire la).retire lb,(a.data.retire ra).retire rb,t.keeps.next.trans a.left,
    t.keeps.next.trans a.right,frm.map ?_⟩
  rintro _ ⟨⟨e,hl⟩,hr⟩
  exact e.resolve_left (fun q => q.elim hl hr)

end Ready
end Ten
end AtgCheck.Zig.Dense
