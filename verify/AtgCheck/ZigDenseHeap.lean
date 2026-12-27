import AtgCheck.ZigExactOps

/-! Logical heap for dense algorithms. A slice stores an allocation
identifier, an offset and a length. A record stores that slice, so
copying a record preserves aliasing. A fresh allocation has no
initialized slots. Dereferences check both the slice and its live
allocation. The grant function models a fallible allocator at every
request, permitting proofs independent of an allocation strategy. -/
namespace AtgCheck.Zig.Dense

inductive Medium
  | element | index | flag
  deriving DecidableEq, Repr

structure Allocation where
  owner : ℕ
  kind : Medium
  size : ℕ
  deriving DecidableEq, Repr

structure Span where
  id : ℕ
  start : ℕ
  len : ℕ
  deriving DecidableEq, Repr

structure Address where
  span : Span
  index : ℕ
  deriving DecidableEq, Repr

structure Mat where
  allocator : ℕ
  rows : ℕ
  cols : ℕ
  data : Span
  deriving DecidableEq, Repr

structure Tensor where
  allocator : ℕ
  dims : Span
  data : Span
  deriving DecidableEq, Repr

structure Heap (K : Type) where
  next : ℕ := 0
  grant : ℕ → ℕ → Medium → ℕ → Bool := fun _ _ _ _ => true
  table : ℕ → Option Allocation := fun _ => none
  data : ℕ → ℕ → Option K := fun _ _ => none
  words : ℕ → ℕ → Option ℕ := fun _ _ => none
  flags : ℕ → ℕ → Option Bool := fun _ _ => none

variable {K L A B : Type} {p owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}

abbrev Outcome (K A : Type) := Heap K × Result A
abbrev Effect (K A : Type) := Heap K → Outcome K A

def Span.drop (v : Span) (i : ℕ) : Result Span :=
  if i ≤ v.len then .ok ⟨v.id,v.start+i,v.len-i⟩ else .error (.trap .outOfBounds)

def Span.slice (v : Span) (i j : ℕ) : Result Span :=
  if i ≤ j ∧ j ≤ v.len then .ok ⟨v.id,v.start+i,j-i⟩ else .error (.trap .outOfBounds)

def Span.separate (v w : Span) : Prop :=
  v.id ≠ w.id ∨ v.len = 0 ∨ w.len = 0 ∨ v.start + v.len ≤ w.start ∨ w.start + w.len ≤ v.start

instance (v w : Span) : Decidable (v.separate w) := by unfold Span.separate; infer_instance

namespace Heap

def owns (h : Heap K) (a : ℕ) (kind : Medium) (v : Span) : Prop :=
  v.id < h.next ∧ h.table v.id = some ⟨a,kind,v.len⟩ ∧ v.start = 0

def valid (h : Heap K) (kind : Medium) (v : Span) : Bool :=
  v.id < h.next && match h.table v.id with
    | none => false
    | some a => a.kind = kind && v.start + v.len ≤ a.size

def accepts (h : Heap K) (a : ℕ) (kind : Medium) (n : ℕ) : Bool :=
  n = 0 || h.grant h.next a kind n

def fresh (h : Heap K) (n : ℕ) : Span := ⟨h.next,0,n⟩

def reserve (h : Heap K) (a : ℕ) (kind : Medium) (n : ℕ) : Heap K :=
  { h with
    next := h.next + 1
    table := fun i => if i = h.next then some ⟨a,kind,n⟩ else h.table i
    data := fun i => if i = h.next then fun _ => none else h.data i
    words := fun i => if i = h.next then fun _ => none else h.words i
    flags := fun i => if i = h.next then fun _ => none else h.flags i }

def alloc (h : Heap K) (a : ℕ) (kind : Medium) (n : ℕ) : Outcome K Span :=
  if h.accepts a kind n then (h.reserve a kind n,.ok (h.fresh n))
  else (h,.error (.err .outOfMemory))

def retire (h : Heap K) (v : Span) : Heap K :=
  { h with table := fun i => if i = v.id then none else h.table i }

def free (h : Heap K) (a : ℕ) (kind : Medium) (v : Span) : Outcome K Unit :=
  if v.id < h.next ∧ h.table v.id = some ⟨a,kind,v.len⟩ ∧ v.start = 0
  then (h.retire v,.ok ()) else (h,.error (.trap .badControl))

def load (h : Heap K) (v : Span) (i : ℕ) : Result K :=
  if h.valid .element v ∧ i < v.len then
    match h.data v.id (v.start+i) with
    | none => .error (.trap .uninitialized)
    | some x => .ok x
  else .error (.trap .outOfBounds)

def replace (h : Heap K) (id : ℕ) (f : ℕ → Option K) : Heap K :=
  { h with data := fun j => if j = id then f else h.data j }

def put (h : Heap K) (v : Span) (i : ℕ) (x : K) : Heap K :=
  h.replace v.id (fun j => if j = v.start+i then some x else h.data v.id j)

def store (h : Heap K) (v : Span) (i : ℕ) (x : K) : Outcome K Unit :=
  if h.valid .element v ∧ i < v.len then (h.put v i x,.ok ())
  else (h,.error (.trap .outOfBounds))

def overwrite (h : Heap K) (v : Span) (f : ℕ → Option K) : Heap K :=
  h.replace v.id fun j =>
    if v.start ≤ j ∧ j < v.start + v.len then f (j-v.start) else h.data v.id j

def fill (h : Heap K) (v : Span) (x : K) : Outcome K Unit :=
  if h.valid .element v then (h.overwrite v (fun _ => some x),.ok ())
  else (h,.error (.trap .outOfBounds))

def copied (h : Heap K) (dst src : Span) : Heap K :=
  h.overwrite dst (fun i => h.data src.id (src.start+i))

def copy (h : Heap K) (dst src : Span) : Outcome K Unit :=
  if dst.len ≠ src.len then (h,.error (.trap .lengthMismatch))
  else if h.valid .element dst ∧ h.valid .element src ∧ dst.separate src
  then (h.copied dst src,.ok ())
  else (h,.error (.trap .badControl))

end Heap
end AtgCheck.Zig.Dense
