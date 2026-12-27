import AtgCheck.ZigMatrixRelease
import AtgCheck.ZigDenseOutcome

/-! Initialization checks the product before consulting the allocator.
A successful call creates exactly one fresh block and initializes
every entry, preserving all caller storage. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def blank (h : Heap K) (owner m n : ℕ) : Mat :=
  ⟨owner,m,n,h.fresh (m*n)⟩

def filled (h : Heap K) (owner m n : ℕ) (x : K) : Heap K :=
  (h.reserve owner .element (m*n)).overwrite (h.fresh (m*n)) (fun _ => some x)

def request (p : ℕ) (h : Heap K) (owner m n : ℕ) (body : Outcome K A) : Outcome K A :=
  if m*n < 2^p then
    if h.accepts owner .element (m*n) then body
    else (h,.error (.err .outOfMemory))
  else (h,.error (.err .overflow))

def initialized (p : ℕ) (h : Heap K) (owner m n : ℕ) (x : K) : Outcome K Mat :=
  request p h owner m n (filled h owner m n x,.ok (blank h owner m n))

structure Ready (p : ℕ) (h g : Heap K) (owner m n : ℕ) (out : Mat) : Prop where
  shape : out.Valid p g
  rows : out.rows = m
  cols : out.cols = n
  allocated : out.allocator = owner
  fresh : h.Fresh g owner .element out.data

namespace Ready
variable {g : Heap K} {out : Mat} {x : K}

theorem put (a : Ready p h g owner m n out) (i : ℕ) (x : K) :
    Ready p h (g.put out.data i x) owner m n out :=
  ⟨a.shape.put _ _ _,a.rows,a.cols,a.allocated,a.fresh.put i x⟩

theorem overwrite (a : Ready p h g owner m n out) (f : ℕ → Option K) :
    Ready p h (g.overwrite out.data f) owner m n out :=
  ⟨⟨a.shape.rows,a.shape.cols,a.shape.size,a.shape.length,a.shape.live⟩,
    a.rows,a.cols,a.allocated,a.fresh.overwrite f⟩

theorem size (a : Ready p h g owner m n out) : out.data.len = m*n :=
  a.shape.length.trans (congrArg₂ (· * ·) a.rows a.cols)

theorem owns (a : Ready p h g owner m n out) : g.owns out.allocator .element out.data :=
  a.allocated.symm ▸ a.fresh.owns

end Ready

theorem prepare (h : Heap K) (owner : ℕ) (hm : Fits p m) (hn : Fits p n)
    (hc : Fits p (m*n)) (x : K) :
    Ready p h (filled h owner m n x) owner m n (blank h owner m n) := by
  have fresh := (Heap.Fresh.reserve h owner .element (m*n)).overwrite (fun _ => some x)
  exact ⟨⟨hm,hn,hc,rfl,fresh.owns.valid⟩,rfl,rfl,rfl,fresh⟩

theorem filled_read (h : Heap K) (owner : ℕ) (x : K) (hi : i < m*n) :
    (filled h owner m n x).load (blank h owner m n).data i = .ok x :=
  Heap.load_fill (Heap.fresh_owns h owner .element (m*n)).valid hi x

theorem init_run (p fuel : ℕ) (f : Links K) (h : Heap K) (owner m n : ℕ) :
    init.run p fuel f (owner,m,n,()) h = initialized p h owner m n f.ops.zero := by
  simp only [init,Method.run,Code.run_bind,Call.eval,Term.eval,Slot.get,ok_bind,Binary.eval,
    Checked.eval,Code.run_write,Write.eval,Code.run_ret]
  unfold initialized request
  by_cases hc : m*n < 2^p
  · have e : check p .ptr (m*n) (.err .overflow) = .ok (m*n) := if_pos hc
    rw [e,ok_bind,if_pos hc]
    by_cases grant : h.accepts owner .element (m*n)
    · rw [if_pos grant]
      have alloc : h.alloc owner .element (m*n) =
          (h.reserve owner .element (m*n),.ok (h.fresh (m*n))) := if_pos grant
      simp only [pure,Except.pure,invoke_ok,alloc,Outcome.seq_ok,
        Heap.fill_eq (Heap.fresh_owns h owner .element (m*n)).valid]
      rfl
    rw [if_neg grant]
    have alloc : h.alloc owner .element (m*n) = (h,.error (.err .outOfMemory)) := if_neg grant
    simp only [pure,Except.pure,invoke_ok,alloc,Outcome.seq_error]
  have e : check p .ptr (m*n) (.err .overflow) = .error (.err .overflow) := if_neg hc
  rw [e,if_neg hc]
  rfl

def InitCorrect (proc : Method Build .mat) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (owner m n : ℕ),
    let out := proc.run p fuel f (owner,m,n,()) h
    out = initialized p h owner m n f.ops.zero ∧
    (Fits p m → Fits p n → ∀ d, out.2 = .ok d →
      Ready p h out.1 owner m n d ∧ ∀ i < m*n, out.1.load d.data i = .ok f.ops.zero)

theorem init_correct : InitCorrect init := by
  intro K p fuel f h owner m n
  rw [init_run]
  refine ⟨rfl,?_⟩
  intro hm hn d ho
  unfold initialized request at ho ⊢
  split at ho <;> rename_i hc
  · split at ho <;> rename_i grant
    · rw [if_pos hc,if_pos grant]
      cases ho
      exact ⟨prepare h owner hm hn hc f.ops.zero,fun _ hi => filled_read _ _ _ hi⟩
    contradiction
  contradiction

end Mtx
end AtgCheck.Zig.Dense
