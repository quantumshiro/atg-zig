import AtgCheck.ZigDenseDuplicate
import AtgCheck.ZigDensePrefix
import AtgCheck.ZigSize
import AtgCheck.ZigEncode

/-! Dense tensor representation. Dimensions are logical lists,
but both lengths and positions are checked machine words. A scalar
has no dimensions and occupies exactly one cell. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {ds cs es : List ℕ} {d e out : Tensor} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop}

structure Shape (p : ℕ) (ds : List ℕ) : Prop where
  length : Fits p ds.length
  size : Fits p ds.prod
  positive : 0 < ds.prod

namespace Shape

theorem one (a : Shape p ds) : Fits p 1 := lt_of_le_of_lt a.positive a.size

theorem width (a : Shape p ds) : 0 < p := by
  have hp := a.one
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he] at hp
  exact Nat.lt_irrefl 1 hp

theorem digit (a : Shape p ds) (b : Digits ds cs) : Fits p (position ds cs) := b.bound.trans a.size

theorem size_run (a : Shape p ds) (fuel : ℕ) :
    (Kernels.size.run p fuel {} (ds,())).2 = .ok ds.prod :=
  ((Size.correct p fuel {} ds a.width).2.2.2 _).mpr ⟨rfl,a.positive,a.size⟩

theorem encode_run (a : Shape p ds) (fuel : ℕ) (b : Digits ds cs) :
    (Kernels.encode.run p fuel {} (ds,cs,())).2 = .ok (position ds cs) :=
  ((Encode.correct p fuel {} ds cs).2.2 _).mpr ⟨b,rfl,a.digit b⟩

end Shape

namespace Tensor

structure Valid (p : ℕ) (h : Heap K) (d : Tensor) (ds : List ℕ) : Prop where
  shape : Shape p ds
  dims : h.Words d.dims ds
  live : h.valid .element d.data = true
  len : d.data.len = ds.prod

def Entries (rep : K → R → Prop) (h : Heap K) (d : Tensor) (X : ℕ → R) : Prop :=
  Prefix rep h d.data X d.data.len

structure Model (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Tensor)
    (ds : List ℕ) (X : ℕ → R) : Prop where
  valid : Valid p h d ds
  entries : Entries rep h d X

namespace Valid

theorem id (a : Valid p h d ds) : d.data.id < h.next := Heap.valid_id a.live

theorem dims_id (a : Valid p h d ds) : d.dims.id < h.next := Heap.valid_id a.dims.valid

theorem transfer (a : Valid p h d ds) (keep : Heap.Keeps h.next h g) : Valid p g d ds :=
  ⟨a.shape,a.dims.advance keep,keep.valid a.id a.live,a.len⟩

theorem replace (a : Valid p h d ds) (i : ℕ) (f : ℕ → Option K) :
    Valid p (h.replace i f) d ds := ⟨a.shape,a.dims.replace i f,a.live,a.len⟩

theorem put (a : Valid p h d ds) (v : Span) (i : ℕ) (x : K) :
    Valid p (h.put v i x) d ds := a.replace _ _

theorem bound (a : Valid p h d ds) (b : Digits ds cs) : position ds cs < d.data.len :=
  b.bound.trans_eq a.len.symm

theorem width (a : Valid p h d ds) : Fits p d.data.len := a.len.symm ▸ a.shape.size

end Valid

theorem Entries.congr (a : Entries rep h d X) (he : ∀ i < d.data.len, Y i = X i) :
    Entries rep h d Y := by
  intro i hi
  rw [he i hi]
  exact a i hi

theorem Entries.put (a : Entries rep h d X) (hd : Valid p h d ds)
    (hi : i < d.data.len) (hx : rep x (Y i))
    (he : ∀ j < d.data.len, j ≠ i → Y j = X j) :
    Entries rep (h.put d.data i x) d Y := by
  intro j hj
  by_cases same : j = i
  · subst j
    exact Cell.at_put hd.live hi hx
  rw [he j hj same]
  exact (a j hj).away same x

theorem Model.transfer (a : Model p rep h d ds X) (keep : Heap.Keeps h.next h g) :
    Model p rep g d ds X :=
  ⟨a.valid.transfer keep,fun i hi => (a.entries i hi).advance keep a.valid.id⟩

theorem Model.entry (a : Model p rep h d ds X) (b : Digits ds cs) :
    Cell rep h d.data (position ds cs) (X (position ds cs)) := a.entries _ (a.valid.bound b)

theorem Model.flat (a : Model p rep h d ds X) (hi : i < ds.prod) :
    Cell rep h d.data i (X i) := a.entries _ (hi.trans_eq a.valid.len.symm)

end Tensor
end AtgCheck.Zig.Dense
