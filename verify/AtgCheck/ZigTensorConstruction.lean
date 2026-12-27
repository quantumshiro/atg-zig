import AtgCheck.ZigTensorRelease
import AtgCheck.ZigDenseDeferred

/-! Exact allocation-order equation for the tensor constructor.
A failed data request first releases the private shape copy. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def layout (p fuel : ℕ) (f : Links K) : Links K :=
  { f with
    size := fun ds => (Kernels.size.run p fuel {} (ds,())).2
    encode := fun ds cs => (Kernels.encode.run p fuel {} (ds,cs,())).2 }

def blank (h : Heap K) (owner : ℕ) (dims : Span) (len : ℕ) : Tensor :=
  ⟨owner,dims,h.fresh len⟩

def filled (h : Heap K) (owner len : ℕ) (x : K) :=
  (h.reserve owner .element len).overwrite (h.fresh len) (fun _ => some x)

abbrev Shaped : Env := ("shape",.words)::("len",.word)::Build

def dataBody : Code .tensor Shaped :=
  .bind "data" false (.alloc d₂ d₁) <|
  .write (.fill d₀ .zero) <|
  .ret (.tensor d₃ (.unary .frozen d₁) d₀)

def dataRequest (h : Heap K) (owner : ℕ) (dims : Span) (len : ℕ) (x : K) : Outcome K Tensor :=
  if h.accepts owner .element len then
    (filled h owner len x,.ok (blank h owner dims len))
  else (h,.error (.err .outOfMemory))

theorem initialize_run (p fuel : ℕ) (f : Links K) (h : Heap K) (owner len : ℕ) (v w : Span) :
    dataBody.run p fuel f (w,len,owner,v,()) h = dataRequest h owner w len f.ops.zero := by
  rw [dataBody,Code.run_bind]
  change (h.alloc owner .element len).seq _ = _
  rw [Heap.alloc,dataRequest]
  split
  · rw [Outcome.seq_ok,Code.run_write]
    change ((h.reserve owner .element len).fill (h.fresh len) f.ops.zero).seq _ = _
    rw [Heap.fill_eq (Heap.fresh_owns ..).valid]
    rfl
  rfl

def build (h : Heap K) (owner : ℕ) (dims : Span) (len : ℕ) (x : K) : Outcome K Tensor :=
  if h.accepts owner .element len then
    (filled h owner len x,.ok (blank h owner dims len))
  else (h.retire dims,.error (.err .outOfMemory))

theorem after_error (errOnly : Bool) (free : Effect K Unit) (h : Heap K) (e : Stop) :
    Outcome.after (A := A) errOnly free (h,.error e) =
      (free h).seq (fun _ g => (g,.error e)) := rfl

def withRelease : Code .tensor Shaped := .cleanup true (.freeWords d₂ d₀) dataBody

theorem withRelease_run (p fuel : ℕ) (f : Links K) (v : Span) (len : ℕ)
    (hw : h.owns owner .index w) :
    withRelease.run p fuel f (w,len,owner,v,()) h = build h owner w len f.ops.zero := by
  rw [withRelease,Code.run_free_words _ _ _ _ (by decide) (by decide),initialize_run]
  · rw [dataRequest,build]
    split
    · rfl
    rw [after_error]
    change (h.free owner .index w).seq _ = _
    rw [hw.free]
    rfl
  rw [initialize_run,dataRequest]
  split <;> trivial

def initialized (h : Heap K) (owner : ℕ) (v : Span) (len : ℕ) (x : K) : Outcome K Tensor :=
  if h.accepts owner .index v.len then
    build (h.duplicated owner v) owner (h.fresh v.len) len x
  else (h,.error (.err .outOfMemory))

theorem init_run (fuel : ℕ) (f : Links K) (owner : ℕ) (hp : 0 < p) (hv : h.Words v ds) :
    init.run p fuel (layout p fuel f) (owner,v,()) h =
      invoke h (Size.product p 1 ds) (fun n g => initialized g owner v n f.ops.zero) := by
  have src : init.body =
      .decl "len" false false (.unary .size d₁) (.bind "shape" false (.dupe d₁ d₂) withRelease) :=
    rfl
  rw [Method.run,src,Code.run_decl]
  change invoke h (h.indices v >>= (layout p fuel f).size) _ = _
  rw [hv.indices,ok_bind]
  change invoke h (Kernels.size.run p fuel {} (ds,())).2 _ = _
  rw [(Size.correct p fuel {} ds hp).2.1]
  cases Size.product p 1 ds with
  | error => rfl
  | ok n =>
    rw [invoke_ok,invoke_ok,Code.run_bind]
    change (h.dupe owner v).seq _ = _
    rw [Heap.dupe_eq hv,initialized]
    split
    · rw [Outcome.seq_ok]
      exact withRelease_run p fuel (layout p fuel f) v n (Heap.duplicate_fresh h owner v).owns
    rfl

end Ten
end AtgCheck.Zig.Dense
