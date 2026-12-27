import AtgCheck.ZigMatrixInit

/-! fromSlice checks for overflow and exact length before allocating.
The memcpy proof permits any valid source window. It preserves all
old storage and copies each slot, including its initialization bit. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def withInit (p fuel : ℕ) (f : Links K) : Links K :=
  { withAccess p fuel f with
    init := fun a m n => init.run p fuel f (a,m,n,())
    deinit := fun d => deinit.run p fuel f (some d,()) }

theorem linked_init (p fuel : ℕ) (f : Links K) (h : Heap K) (a m n : ℕ) :
    (withInit p fuel f).init a m n h = initialized p h a m n f.ops.zero :=
  init_run p fuel f h a m n

theorem linked_deinit (p fuel : ℕ) (f : Links K) (ho : h.owns d.allocator .element d.data) :
    (withInit p fuel f).deinit d h = (h.retire d.data,.ok ()) :=
  deinit_owned p fuel f ho

def copied (h : Heap K) (owner m n : ℕ) (v : Span) (x : K) : Heap K :=
  (filled h owner m n x).copied (h.fresh (m*n)) v

def imported (p : ℕ) (h : Heap K) (owner m n : ℕ) (v : Span) (x : K) : Outcome K Mat :=
  if m*n < 2^p then
    if m*n ≠ v.len then (h,.error (.err .invalidShape))
    else request p h owner m n (copied h owner m n v x,.ok (blank h owner m n))
  else (h,.error (.err .overflow))

theorem copy_region (a : ℕ) (hm : Fits p m) (hn : Fits p n) (hc : Fits p (m*n))
    (hv : h.valid .element v = true) (he : m*n = v.len) (x : K) :
    (filled h a m n x).copy (blank h a m n).data v = (copied h a m n v x,.ok ()) := by
  have ready := prepare h a hm hn hc x
  have hi := Heap.valid_id hv
  exact Heap.copy_eq ready.shape.live (ready.fresh.keeps.valid hi hv)
    ((ready.size).trans he) (Or.inl hi.ne')

theorem copy_read (a : ℕ) (hm : Fits p m) (hn : Fits p n) (hc : Fits p (m*n))
    (hv : h.valid .element v = true) (he : m*n = v.len) (x : K) (hi : i < m*n) :
    (copied h a m n v x).load (blank h a m n).data i = h.load v i := by
  have ready := prepare h a hm hn hc x
  have id := Heap.valid_id hv
  exact (Heap.load_copied ready.shape.live (ready.fresh.keeps.valid id hv)
    (ready.size.trans he) hi).trans (ready.fresh.keeps.load id hv i)

theorem fromSlice_run (fuel : ℕ) (f : Links K) (owner : ℕ)
    (hm : Fits p m) (hn : Fits p n) (hv : h.valid .element v = true) :
    fromSlice.run p fuel (withInit p fuel f) (owner,m,n,v,()) h =
      imported p h owner m n v f.ops.zero := by
  simp only [fromSlice,Method.run,Code.run_guard_error,Term.eval,Slot.get,Binary.eval,Unary.eval,
    Checked.eval,ok_bind,Code.run_bind,Call.eval,Code.run_write,Write.eval,Code.run_ret,
    pure,Except.pure,invoke_ok,linked_init]
  unfold imported
  by_cases hc : m*n < 2^p
  · have ec : check p .ptr (m*n) (.err .overflow) = .ok (m*n) := if_pos hc
    rw [ec,ok_bind,if_pos hc]
    simp only [Cmp.eval,invoke_ok,decide_eq_true_eq]
    by_cases hs : m*n ≠ v.len
    · simp only [if_pos hs]
    have he := not_not.mp hs
    simp only [if_neg hs,initialized,request,if_pos hc]
    by_cases hg : h.accepts owner .element (m*n)
    · simp only [if_pos hg,Outcome.seq_ok,copy_region owner hm hn hc hv he]
    simp only [if_neg hg,Outcome.seq_error]
  have ec : check p .ptr (m*n) (.err .overflow) = .error (.err .overflow) := if_neg hc
  rw [ec,if_neg hc]
  rfl

def FromSliceCorrect (proc : Method Input .mat) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (a m n : ℕ) (v : Span),
    Fits p m → Fits p n → h.valid .element v = true →
    let out := proc.run p fuel (withInit p fuel f) (a,m,n,v,()) h
    out = imported p h a m n v f.ops.zero ∧
      ∀ d, out.2 = .ok d → Ready p h out.1 a m n d ∧ m*n = v.len ∧
        ∀ i < m*n, out.1.load d.data i = h.load v i

theorem fromSlice_correct : FromSliceCorrect fromSlice := by
  intro K p fuel f h a m n v hm hn hv
  rw [fromSlice_run fuel f a hm hn hv]
  refine ⟨rfl,?_⟩
  intro d ho
  unfold imported request at ho ⊢
  split at ho <;> rename_i hc
  · rw [if_pos hc]
    split at ho <;> rename_i mismatch
    · contradiction
    have he := not_not.mp mismatch
    rw [if_neg mismatch,if_pos hc]
    split at ho <;> rename_i hg
    · rw [if_pos hg]
      cases ho
      exact ⟨(prepare h a hm hn hc f.ops.zero).overwrite
        (fun i => (filled h a m n f.ops.zero).data v.id (v.start+i)),he,
        fun _ hi => copy_read _ hm hn hc hv he _ hi⟩
    contradiction
  contradiction

end Mtx
end AtgCheck.Zig.Dense
