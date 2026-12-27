import AtgCheck.ZigDenseWrite

/-! Synchronized for loops. Operand descriptors are evaluated once.
Each iteration then loads the captured values from the current heap
or produces actual addresses for pointer captures. A length mismatch
traps before the first iteration. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

structure Track (K A : Type) where
  count : Option ℕ
  fetch : ℕ → Heap K → Result A

namespace Track
variable {S C : Type} {t : Track K A} {u : Track K B}

def range (lo hi : ℕ) : Result (Track K ℕ) :=
  if lo ≤ hi then .ok ⟨some (hi-lo),fun j _ => .ok (lo+j)⟩
  else .error (.trap .outOfBounds)

def counter : Track K ℕ := ⟨none,fun j _ => .ok j⟩
def values (v : Span) : Track K K := ⟨some v.len,fun j h => h.load v j⟩
def addresses (v : Span) : Track K Address := ⟨some v.len,fun j _ => .ok ⟨v,j⟩⟩
def indices (v : Span) : Track K ℕ := ⟨some v.len,fun j h => h.loadWord v j⟩
def flags (v : Span) : Track K Bool := ⟨some v.len,fun j h => h.loadFlag v j⟩
def listed (xs : List A) : Track K A := ⟨some xs.length,fun j _ =>
  if hj : j < xs.length then .ok xs[j] else .error (.trap .outOfBounds)⟩

def merge : Option ℕ → Option ℕ → Result (Option ℕ)
  | none, b => .ok b
  | a, none => .ok a
  | some i, some j =>
    if i = j then .ok (some i) else .error (.trap .lengthMismatch)

def pair (t : Track K A) (u : Track K B) (n : Option ℕ) : Track K (A × B) :=
  ⟨n,fun i h => do return (← t.fetch i h,← u.fetch i h)⟩

def zip (t : Track K A) (u : Track K B) : Result (Track K (A × B)) := do
  return t.pair u (← merge t.count u.count)

theorem zip_eq (ht : t.count = some n) (hu : u.count = some n) :
    t.zip u = .ok (t.pair u (some n)) := by
  rw [zip,ht,hu,merge,if_pos rfl]
  rfl

theorem zip_counter (t : Track K A) :
    t.zip counter = .ok (t.pair counter t.count) := by
  rw [zip]
  cases t.count <;> rfl

theorem zip_mismatch (ht : t.count = some n) (hu : u.count = some m) (hne : n ≠ m) :
    t.zip u = .error (.trap .lengthMismatch) := by
  rw [zip,ht,hu,merge,if_neg hne]
  rfl

def steps (t : Track K A) (body : A → Action (S × Heap K) B) :
    ℕ → ℕ → Action (S × Heap K) B
  | 0, _, z => Run.pure z
  | n+1, i, z => Run.expect z (t.fetch i z.2) fun a =>
    Run.step (body a z) (steps t body n (i+1))

def loop (t : Result (Track K A)) (body : A → Action (S × Heap K) B) :
    Action (S × Heap K) B := fun z =>
  Run.expect z t fun tr =>
    match tr.count with
    | none => (z,.halt (.trap .badControl))
    | some n => tr.steps body n 0 z

theorem loop_eq (ht : t.count = some n) (body : A → Action (S × Heap K) B) (z : S × Heap K) :
    loop (.ok t) body z = t.steps body n 0 z := by
  rw [loop,Run.expect_ok,ht]

end Track

inductive Source (Γ : Env) : Kind → Type
  | range (lo hi : Term Γ .word) : Source Γ .word
  | counter : Source Γ .word
  | values (v : Term Γ .view) : Source Γ .item
  | addresses (v : Term Γ .view) : Source Γ .address
  | indices (v : Term Γ .indices) : Source Γ .word
  | positions (v : Term Γ .words) : Source Γ .position
  | flags (v : Term Γ .flags) : Source Γ .boolean
  | maps (v : Term Γ .maps) : Source Γ .mat
  | two (x y : Term Γ .tensor) : Source Γ .tensor

def Source.eval (p : ℕ) (h : Heap K) (f : Links K) (s : Stack K Γ) :
    {a : Kind} → Source Γ a → Result (Track K (Value K a))
  | _, .range lo hi => do Track.range (← lo.eval p h f s) (← hi.eval p h f s)
  | _, .counter => .ok Track.counter
  | _, .values v => do return Track.values (← v.eval p h f s)
  | _, .addresses v => do return Track.addresses (← v.eval p h f s)
  | _, .indices v => do return Track.indices (← v.eval p h f s)
  | _, .positions v => do return Track.addresses (← v.eval p h f s)
  | _, .flags v => do return Track.flags (← v.eval p h f s)
  | _, .maps v => do return Track.listed (← v.eval p h f s)
  | _, .two x y => do return Track.listed [← x.eval p h f s,← y.eval p h f s]

def Source.zip (p : ℕ) (h : Heap K) (f : Links K) (s : Stack K Γ)
    (x : Source Γ a) (y : Source Γ b) : Result (Track K (Value K a × Value K b)) := do
  (← x.eval p h f s).zip (← y.eval p h f s)

def Source.triple (p : ℕ) (h : Heap K) (f : Links K) (s : Stack K Γ)
    (x : Source Γ a) (y : Source Γ b) (z : Source Γ c) :
    Result (Track K (Value K a × Value K b × Value K c)) := do
  (← x.eval p h f s).zip (← y.zip p h f s z)

end AtgCheck.Zig.Dense
