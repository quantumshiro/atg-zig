import AtgCheck.ZigMatrixModel

/-! Allocation and cleanup rules for matrix results. The contract
checks the product size, the allocator decision and the specified
matrix relation. Failure of scalar arithmetic requires release of
the partial result and preservation of caller storage. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

def ResultOf (p : ℕ) (h : Heap K) (a m n : ℕ) (P : Heap K → Mat → Prop)
    (g : Heap K) (d : Mat) : Prop := Ready p h g a m n d ∧ P g d

def Produces (p : ℕ) (h : Heap K) (a m n : ℕ) (allow : Stop → Prop)
    (P : Heap K → Mat → Prop) (y : Outcome K Mat) : Prop :=
  if m*n < 2^p then
    if h.accepts a .element (m*n) then Clean h allow (ResultOf p h a m n P) y
    else y = (h,.error (.err .outOfMemory))
  else y = (h,.error (.err .overflow))

def Elements (rep : K → R → Prop) (X : ℕ → ℕ → R) (g : Heap K) (d : Mat) :=
  Mat.Entries rep g d X

def Stopped (p : ℕ) (h : Heap K) (owner m n : ℕ) (d : Mat) (allow : Stop → Prop)
    (g : Heap K) (e : Stop) : Prop :=
  Ready p h g owner m n d ∧ allow e ∧ ∃ fault, e = .err fault

namespace Produces
variable {y : Outcome K Mat}

theorem success (q : Produces p h owner m n allow P y) (ho : y.2 = .ok d) :
    Ready p h y.1 owner m n d ∧ P y.1 d := by
  unfold Produces at q
  split at q
  · split at q
    · exact q.success ho
    rw [q] at ho
    contradiction
  rw [q] at ho
  contradiction

theorem complete (q : Produces p h owner m n Family.Never P y)
    (size : Fits p (m*n)) (grant : h.accepts owner .element (m*n) = true) :
    ∃ d, y.2 = .ok d ∧ Ready p h y.1 owner m n d ∧ P y.1 d := by
  unfold Produces at q
  unfold Fits at size
  rw [if_pos size,if_pos grant] at q
  exact q.total

theorem map {P' : Heap K → Mat → Prop} (q : Produces p h owner m n allow P y)
    (imp : ∀ g out, Ready p h g owner m n out → P g out → P' g out) :
    Produces p h owner m n allow P' y := by
  unfold Produces at q ⊢
  split_ifs at q ⊢
  · exact q.map (fun _ he => he) (fun _ _ h => ⟨h.1,imp _ _ h.1 h.2⟩)
  · exact q
  exact q

theorem failure (q : Produces p h owner m n allow P y) {e : Stop} (ho : y.2 = .error e) :
    (e = .err .overflow ∨ e = .err .outOfMemory ∨ allow e) ∧ h.Restored y.1 := by
  unfold Produces at q
  split at q
  · split at q
    · exact ⟨Or.inr (Or.inr (q.failure ho).1),(q.failure ho).2⟩
    rw [q] at ho ⊢
    cases ho
    exact ⟨Or.inr (Or.inl rfl),Heap.Restored.refl _⟩
  rw [q] at ho ⊢
  cases ho
  exact ⟨Or.inl rfl,Heap.Restored.refl _⟩

end Produces

theorem initialized_entries (h : Heap K) (a m n : ℕ) (x : K) :
    Mat.Entries Eq (filled h a m n x) (blank h a m n) (fun _ _ => x) := by
  intro i j hi hj
  exact Mat.Entry.eq_iff.mpr (filled_read h a x (Rect.address_lt hi hj))

theorem launch (owner : ℕ) (hm : Fits p m) (hn : Fits p n) (f : Links K)
    (body : Mat → Effect K Mat)
    (run : ∀ d g, Ready p h g owner m n d → Mat.Entries Eq g d (fun _ _ => f.ops.zero) →
      Clean h allow (ResultOf p h owner m n P) (body d g)) :
    Produces p h owner m n allow P
      (Outcome.seq (initialized p h owner m n f.ops.zero) body) := by
  unfold Produces initialized request
  split <;> rename_i hc
  · split
    · exact run _ _ (prepare h owner hm hn hc f.ops.zero) (initialized_entries h owner m n f.ops.zero)
    rfl
  rfl

end Mtx
end AtgCheck.Zig.Dense
