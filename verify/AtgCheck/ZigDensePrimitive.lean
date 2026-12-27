import AtgCheck.ZigDenseStack

/-! Primitive operations of the dense source subset. Expressions are
read-only. Calls with visible heap effects are separate statements.
Matrix and tensor views keep their original allocation identifier. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

inductive Unary : Kind → Kind → Type
  | not : Unary .boolean .boolean
  | count : Unary .boolean .word
  | deref : Unary .address .item
  | unbox : Unary .position .word
  | mat : Unary .matRef .mat
  | tensor : Unary .tensorRef .tensor
  | allocator : Unary .mat .allocator
  | rows : Unary .mat .word
  | cols : Unary .mat .word
  | data : Unary .mat .view
  | tAllocator : Unary .tensor .allocator
  | dims : Unary .tensor .indices
  | tData : Unary .tensor .view
  | readonly : Unary .view .values
  | frozen : Unary .words .indices
  | len : Unary .view .word
  | countValues : Unary .values .word
  | countIndices : Unary .indices .word
  | countWords : Unary .words .word
  | countMaps : Unary .maps .word
  | size : Unary .indices .word
  | conj : Unary .item .item
  | group : Unary .word .word

def Unary.eval (h : Heap K) (f : Links K) :
    {a b : Kind} → Unary a b → Value K a → Result (Value K b)
  | _, _, .not, b => .ok (!b)
  | _, _, .count, b => .ok (if b then 1 else 0)
  | _, _, .deref, x => h.load x.span x.index
  | _, _, .unbox, x => h.loadWord x.span x.index
  | _, _, .mat, some x => .ok x
  | _, _, .mat, none => .error (.trap .uninitialized)
  | _, _, .tensor, some x => .ok x
  | _, _, .tensor, none => .error (.trap .uninitialized)
  | _, _, .allocator, x => .ok x.allocator
  | _, _, .rows, x => .ok x.rows
  | _, _, .cols, x => .ok x.cols
  | _, _, .data, x => .ok x.data
  | _, _, .tAllocator, x => .ok x.allocator
  | _, _, .dims, x => .ok x.dims
  | _, _, .tData, x => .ok x.data
  | _, _, .readonly, x => .ok x
  | _, _, .frozen, x => .ok x
  | _, _, .len, x => .ok x.len
  | _, _, .countValues, x => .ok x.len
  | _, _, .countIndices, x => .ok x.len
  | _, _, .countWords, x => .ok x.len
  | _, _, .countMaps, x => .ok x.length
  | _, _, .size, x => h.indices x >>= f.size
  | _, _, .conj, x => f.ops.conj x
  | _, _, .group, x => .ok x

def Heap.loadFlag (h : Heap K) (v : Span) (i : ℕ) : Result Bool :=
  if h.valid .flag v ∧ i < v.len then
    match h.flags v.id (v.start+i) with
    | none => .error (.trap .uninitialized)
    | some b => .ok b
  else .error (.trap .outOfBounds)

inductive Binary : Kind → Kind → Kind → Type
  | cmp (test : Cmp) : Binary .word .word .boolean
  | bin (op : Bin) : Binary .word .word .word
  | checked (op : Checked) : Binary .word .word .word
  | drop : Binary .view .word .view
  | dropIndices : Binary .words .word .indices
  | index : Binary .view .word .item
  | word : Binary .indices .word .word
  | slot : Binary .words .word .word
  | flag : Binary .flags .word .boolean
  | row : Binary .mat .word .view
  | eql : Binary .item .item .boolean
  | arithmetic (op : Family.Arithmetic) : Binary .item .item .item
  | div : Binary .item .item .item
  | pow : Binary .item .word .item
  | same : Binary .indices .indices .boolean
  | sameShape : Binary .tensor .tensor .boolean
  | encode : Binary .indices .indices .word
  | permutation : Binary .word .indices .unit

def Binary.eval (p : ℕ) (h : Heap K) (f : Links K) :
    {a b c : Kind} → Binary a b c → Value K a → Value K b → Result (Value K c)
  | _, _, _, .cmp test, x, y => .ok (test.eval x y)
  | _, _, _, .bin op, x, y => op.eval p .ptr x y
  | _, _, _, .checked op, x, y => op.eval p x y
  | _, _, _, .drop, v, i => v.drop i
  | _, _, _, .dropIndices, v, i => v.drop i
  | _, _, _, .index, v, i => h.load v i
  | _, _, _, .word, v, i => h.loadWord v i
  | _, _, _, .slot, v, i => h.loadWord v i
  | _, _, _, .flag, v, i => h.loadFlag v i
  | _, _, _, .row, d, i => f.row h d i
  | _, _, _, .eql, x, y => f.ops.eql x y
  | _, _, _, .arithmetic op, x, y => op.call f.ops x y
  | _, _, _, .div, x, y => f.ops.div x y
  | _, _, _, .pow, x, n => f.ops.pow x n
  | _, _, _, .same, e, d => do
    let x ← h.indices e
    let y ← h.indices d
    return decide (x = y)
  | _, _, _, .sameShape, x, y => f.sameShape h x y
  | _, _, _, .encode, e, d => do f.encode (← h.indices e) (← h.indices d)
  | _, _, _, .permutation, n, e => f.permutation h n e

end AtgCheck.Zig.Dense
