import AtgCheck.ZigDenseTerm

/-! Heap actions preserve the state on early return, including
failures. Pure operand errors prevent executing a mutating call.
Auxiliary index arrays live in the same allocation namespace. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

def invoke (h : Heap K) (x : Result A) (k : A → Effect K B) : Outcome K B :=
  match x with
  | .error e => (h,.error e)
  | .ok a => k a h

def Outcome.seq (x : Outcome K A) (k : A → Effect K B) : Outcome K B :=
  invoke x.1 x.2 k

theorem invoke_ok (h : Heap K) (x : A) (k : A → Effect K B) : invoke h (.ok x) k = k x h := rfl

theorem invoke_error (h : Heap K) (e : Stop) (k : A → Effect K B) :
    invoke h (.error e) k = (h,.error e) := rfl

theorem Outcome.seq_ok (h : Heap K) (x : A) (k : A → Effect K B) :
    Outcome.seq (h,.ok x) k = k x h := rfl

theorem Outcome.seq_error (h : Heap K) (e : Stop) (k : A → Effect K B) :
    Outcome.seq (h,.error e) k = (h,.error e) := rfl

namespace Heap

def overwriteWords (h : Heap K) (v : Span) (f : ℕ → Option ℕ) : Heap K :=
  { h with words := fun id i =>
    if id = v.id ∧ v.start ≤ i ∧ i < v.start + v.len then f (i-v.start) else h.words id i }

def fillWords (h : Heap K) (v : Span) (x : ℕ) : Outcome K Unit :=
  if h.valid .index v then (h.overwriteWords v (fun _ => some x),.ok ())
  else (h,.error (.trap .outOfBounds))

def dupe (h : Heap K) (a : ℕ) (v : Span) : Outcome K Span :=
  Outcome.seq (h.alloc a .index v.len) fun dst g =>
    if g.valid .index v ∧ dst.separate v then
      (g.overwriteWords dst (fun j => g.words v.id (v.start+j)),.ok dst)
    else (g,.error (.trap .badControl))

def swap (h : Heap K) (x y : Address) : Outcome K Unit :=
  invoke h (do return (← h.load x.span x.index,← h.load y.span y.index)) fun (u,v) g =>
    Outcome.seq (g.store x.span x.index v) fun _ g' => g'.store y.span y.index u

end Heap

inductive Call (Γ : Env) : Kind → Type
  | alloc (a : Term Γ .allocator) (n : Term Γ .word) : Call Γ .view
  | allocWords (a : Term Γ .allocator) (n : Term Γ .word) : Call Γ .words
  | dupe (a : Term Γ .allocator) (v : Term Γ .indices) : Call Γ .words
  | init (qualified : Bool) (a : Term Γ .allocator) (m n : Term Γ .word) : Call Γ .mat
  | fromSlice (a : Term Γ .allocator) (m n : Term Γ .word) (v : Term Γ .values) : Call Γ .mat
  | clone (d : Term Γ .mat) (a : Term Γ .allocator) : Call Γ .mat
  | identity (a : Term Γ .allocator) (n : Term Γ .word) : Call Γ .mat
  | tInit (a : Term Γ .allocator) (dims : Term Γ .indices) : Call Γ .tensor
  | tFromSlice (a : Term Γ .allocator) (dims : Term Γ .indices) (v : Term Γ .values) : Call Γ .tensor
  | tClone (d : Term Γ .tensor) (a : Term Γ .allocator) : Call Γ .tensor
  | combine (d : Term Γ .tensor) (a : Term Γ .allocator) (e : Term Γ .tensor)
      (minus : Term Γ .boolean) : Call Γ .tensor
  | mask (a : Term Γ .allocator) (n : Term Γ .word) (v : Term Γ .indices) : Call Γ .flags
  | groupedShape (a : Term Γ .allocator) (d g : Term Γ .indices) (n : Term Γ .word) : Call Γ .words
  | group (d : Term Γ .tensor) (a : Term Γ .allocator) (g : Term Γ .indices)
      (n : Term Γ .word) : Call Γ .tensor
  | product (d : Term Γ .tensor) (a : Term Γ .allocator) (e : Term Γ .tensor) : Call Γ .tensor
  | applyMap (d : Term Γ .tensor) (a : Term Γ .allocator) (i : Term Γ .word)
      (m : Term Γ .mat) : Call Γ .tensor

def Call.eval (p : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) :
    {a : Kind} → Call Γ a → Outcome K (Value K a)
  | _, .alloc a n =>
    invoke h (do return (← a.eval p h f s,← n.eval p h f s)) fun (o,j) g => g.alloc o .element j
  | _, .allocWords a n =>
    invoke h (do return (← a.eval p h f s,← n.eval p h f s)) fun (o,j) g => g.alloc o .index j
  | _, .dupe a v =>
    invoke h (do return (← a.eval p h f s,← v.eval p h f s)) fun (o,x) g => g.dupe o x
  | _, .init _ a m n =>
    invoke h (do return (← a.eval p h f s,← m.eval p h f s,← n.eval p h f s))
      fun (o,i,j) => f.init o i j
  | _, .fromSlice a m n v =>
    invoke h (do return (← a.eval p h f s,← m.eval p h f s,← n.eval p h f s,← v.eval p h f s))
      fun (o,i,j,x) => f.fromSlice o i j x
  | _, .clone d a =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s)) fun (x,o) => f.clone x o
  | _, .identity a n =>
    invoke h (do return (← a.eval p h f s,← n.eval p h f s)) fun (o,j) => f.identity o j
  | _, .tInit a dims =>
    invoke h (do return (← a.eval p h f s,← dims.eval p h f s)) fun (o,x) => f.tInit o x
  | _, .tFromSlice a dims v =>
    invoke h (do return (← a.eval p h f s,← dims.eval p h f s,← v.eval p h f s))
      fun (o,x,y) => f.tFromSlice o x y
  | _, .tClone d a =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s)) fun (x,o) => f.tClone x o
  | _, .combine d a e minus =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s,← e.eval p h f s,← minus.eval p h f s))
      fun (x,o,y,b) => f.combine x o y b
  | _, .mask a n v =>
    invoke h (do return (← a.eval p h f s,← n.eval p h f s,← v.eval p h f s))
      fun (o,j,x) => f.mask o j x
  | _, .groupedShape a d g n =>
    invoke h (do return (← a.eval p h f s,← d.eval p h f s,← g.eval p h f s,← n.eval p h f s))
      fun (o,x,y,j) => f.groupedShape o x y j
  | _, .group d a g n =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s,← g.eval p h f s,← n.eval p h f s))
      fun (x,o,y,j) => f.group x o y j
  | _, .product d a e =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s,← e.eval p h f s))
      fun (x,o,y) => f.product x o y
  | _, .applyMap d a i m =>
    invoke h (do return (← d.eval p h f s,← a.eval p h f s,← i.eval p h f s,← m.eval p h f s))
      fun (x,o,j,y) => f.applyMap x o j y

end AtgCheck.Zig.Dense
