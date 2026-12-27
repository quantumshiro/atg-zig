import AtgCheck.ZigMatrixAccess

/-! Destruction of an owned matrix. The method frees the exact
block, poisons the pointer receiver, and makes every old window of
that block unreadable. A second attempt is detected before free. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def released (h : Heap K) (d : Option Mat) : Run (State K Pointer) Unit :=
  match d with
  | none => (((none,()),h),.halt (.trap .uninitialized))
  | some v =>
    if v.data.id < h.next ∧
        h.table v.data.id = some ⟨v.allocator,.element,v.data.len⟩ ∧ v.data.start = 0
    then (((none,()),h.retire v.data),.next)
    else (((some v,()),h),.halt (.trap .badControl))

def DeinitCorrect (proc : Method Pointer .unit) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Option Mat),
    proc.body.exec p fuel f ((d,()),h) = released h d

theorem deinit_correct : DeinitCorrect deinit := by
  intro K p fuel f h d
  cases d with
  | none => rfl
  | some d =>
    simp only [deinit,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,Unary.eval,Slot.put,
      released]
    change Control.accept (some d,()) (h.free d.allocator .element d.data) _ = _
    rw [Heap.free]
    split <;> rfl

theorem deinit_owned (p fuel : ℕ) (f : Links K)
    (ho : h.owns d.allocator .element d.data) :
    deinit.run p fuel f (some d,()) h = (h.retire d.data,.ok ()) := by
  unfold Heap.owns at ho
  rw [Method.run,Code.run,deinit_correct,released,if_pos ho]
  rfl

theorem invalidated (p fuel : ℕ) (f : Links K)
    (ho : h.owns d.allocator .element d.data) (hv : v.id = d.data.id) (i : ℕ) :
    (deinit.run p fuel f (some d,()) h).1.load v i = .error (.trap .outOfBounds) := by
  rw [deinit_owned _ _ _ ho]
  exact Heap.no_use_after_free h hv.symm _

end Mtx
end AtgCheck.Zig.Dense
