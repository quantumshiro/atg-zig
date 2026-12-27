import AtgCheck.ZigDenseAccess

/-! Read-only index slices bridge descriptors on the heap and the
list inputs of the checked layout kernels. Index and scalar storage
are disjoint sorts even if K itself is an integer. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {xs ys : List ℕ}

def loadWord (h : Heap K) (v : Span) (i : ℕ) : Result ℕ :=
  if h.valid .index v ∧ i < v.len then
    match h.words v.id (v.start+i) with
    | none => .error (.trap .uninitialized)
    | some x => .ok x
  else .error (.trap .outOfBounds)

def putWord (h : Heap K) (v : Span) (i x : ℕ) : Heap K :=
  { h with words := fun id j =>
    if id = v.id ∧ j = v.start+i then some x else h.words id j }

def storeWord (h : Heap K) (v : Span) (i x : ℕ) : Outcome K Unit :=
  if h.valid .index v ∧ i < v.len then (h.putWord v i x,.ok ())
  else (h,.error (.trap .outOfBounds))

def gather (h : Heap K) (v : Span) : ℕ → Result (List ℕ)
  | 0 => .ok []
  | n+1 => do
    let xs ← gather h v n
    let x ← h.loadWord v n
    return xs ++ [x]

def indices (h : Heap K) (v : Span) := h.gather v v.len

structure Words (h : Heap K) (v : Span) (xs : List ℕ) : Prop where
  valid : h.valid .index v = true
  len : v.len = xs.length
  get : ∀ i, (hi : i < xs.length) → h.words v.id (v.start+i) = some xs[i]

namespace Words

theorem loadWord (hx : h.Words v xs) (hi : i < xs.length) :
    h.loadWord v i = .ok xs[i] := by
  have bound : i < v.len := hi.trans_eq hx.len.symm
  rw [Heap.loadWord,if_pos ⟨hx.valid,bound⟩,hx.get i hi]

theorem gather (hx : h.Words v xs) (hn : n ≤ xs.length) :
    h.gather v n = .ok (xs.take n) := by
  induction n with
  | zero => simp [Heap.gather]
  | succ n ih =>
    rw [Heap.gather,ih (by omega),ok_bind,hx.loadWord (show n < _ from hn),ok_bind,
      List.take_add_one,List.getElem?_eq_getElem (show n < _ from hn)]
    rfl

theorem indices (hx : h.Words v xs) : h.indices v = .ok xs := by
  rw [Heap.indices,hx.len,hx.gather le_rfl,List.take_length]

theorem transfer {b : ℕ} (hx : h.Words v xs) (same : Keeps b h g) (hi : v.id < b) :
    g.Words v xs := by
  refine ⟨same.valid hi hx.valid,hx.len,?_⟩
  intro i hl
  rw [(same.same _ hi).2.2.1,hx.get i hl]

theorem replace (hx : h.Words v xs) (id : ℕ) (f : ℕ → Option K) :
    (h.replace id f).Words v xs := ⟨hx.valid,hx.len,hx.get⟩

theorem put (hx : h.Words v xs) (w : Span) (i : ℕ) (x : K) :
    (h.put w i x).Words v xs := hx.replace _ _

end Words
end Heap
end AtgCheck.Zig.Dense
