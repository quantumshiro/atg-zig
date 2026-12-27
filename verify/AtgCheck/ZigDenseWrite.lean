import AtgCheck.ZigDenseEffects

/-! Stores, initialization, assertions and deallocation. All
operands are evaluated before the heap update. The loop machine
below handles the scope of defer and errdefer separately. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

inductive Write (Γ : Env) where
  | guard (c : Term Γ .boolean)
  | fill (v : Term Γ .view) (x : Term Γ .item)
  | fillWords (v : Term Γ .words) (x : Term Γ .word)
  | copy (v : Term Γ .view) (w : Term Γ .values)
  | store (v : Term Γ .view) (i : Term Γ .word) (x : Term Γ .item)
  | storeWord (v : Term Γ .words) (i x : Term Γ .word)
  | through (v : Term Γ .address) (x : Term Γ .item)
  | index (v : Term Γ .position) (x : Term Γ .word)
  | offset (v : Term Γ .position) (x : Term Γ .word)
  | swap (v w : Term Γ .address)
  | set (d : Term Γ .mat) (i j : Term Γ .word) (x : Term Γ .item)
  | tSet (d : Term Γ .tensor) (v : Term Γ .indices) (x : Term Γ .item)
  | free (a : Term Γ .allocator) (v : Term Γ .view)
  | freeWords (a : Term Γ .allocator) (v : Term Γ .words)
  | freeIndices (a : Term Γ .allocator) (v : Term Γ .indices)
  | freeFlags (a : Term Γ .allocator) (v : Term Γ .flags)
  | deinit (d : Term Γ .mat)
  | tDeinit (d : Term Γ .tensor)
  | decode (d : Term Γ .indices) (i : Term Γ .word) (v : Term Γ .words)
  | attempt (x : Term Γ .unit)

def Write.eval (p : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) :
    Write Γ → Outcome K Unit
  | .guard c => (h,do
      if ← c.eval p h f s then return ()
      else throw (.trap .outOfBounds))
  | .fill v x =>
    invoke h (do return (← v.eval p h f s,← x.eval p h f s)) fun (y,z) g => g.fill y z
  | .fillWords v x =>
    invoke h (do return (← v.eval p h f s,← x.eval p h f s)) fun (y,z) g => g.fillWords y z
  | .copy v w =>
    invoke h (do return (← v.eval p h f s,← w.eval p h f s)) fun (x,y) g => g.copy x y
  | .store v i x =>
    invoke h (do return (← v.eval p h f s,← i.eval p h f s,← x.eval p h f s))
      fun (y,j,z) g => g.store y j z
  | .storeWord v i x =>
    invoke h (do return (← v.eval p h f s,← i.eval p h f s,← x.eval p h f s))
      fun (y,j,z) g => g.storeWord y j z
  | .through v x =>
    invoke h (do return (← v.eval p h f s,← x.eval p h f s)) fun (y,z) g => g.store y.span y.index z
  | .index v x =>
    invoke h (do return (← v.eval p h f s,← x.eval p h f s))
      fun (y,z) g => g.storeWord y.span y.index z
  | .offset v x =>
    invoke h (do
      let d ← v.eval p h f s
      let n ← h.loadWord d.span d.index
      return (d,← Bin.add.eval p .ptr n (← x.eval p h f s)))
      fun (d,n) g => g.storeWord d.span d.index n
  | .swap v w =>
    invoke h (do return (← v.eval p h f s,← w.eval p h f s)) fun (x,y) g => g.swap x y
  | .set d i j x =>
    invoke h (do return (← d.eval p h f s,← i.eval p h f s,← j.eval p h f s,← x.eval p h f s))
      fun (z,u,v,y) => f.set z u v y
  | .tSet d v x =>
    invoke h (do return (← d.eval p h f s,← v.eval p h f s,← x.eval p h f s))
      fun (z,u,y) => f.tSet z u y
  | .free a v =>
    invoke h (do return (← a.eval p h f s,← v.eval p h f s)) fun (o,x) g => g.free o .element x
  | .freeWords a v =>
    invoke h (do return (← a.eval p h f s,← v.eval p h f s)) fun (o,x) g => g.free o .index x
  | .freeIndices a v =>
    invoke h (do return (← a.eval p h f s,← v.eval p h f s)) fun (o,x) g => g.free o .index x
  | .freeFlags a v =>
    invoke h (do return (← a.eval p h f s,← v.eval p h f s)) fun (o,x) g => g.free o .flag x
  | .deinit d => invoke h (d.eval p h f s) f.deinit
  | .tDeinit d => invoke h (d.eval p h f s) f.tDeinit
  | .decode d i v =>
    invoke h (do return (← d.eval p h f s,← i.eval p h f s,← v.eval p h f s))
      fun (x,j,y) => f.decode x j y
  | .attempt x => (h,x.eval p h f s)

end AtgCheck.Zig.Dense
