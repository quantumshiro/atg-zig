import AtgCheck.ZigTensorOpsKernel
import AtgCheck.ZigTensorOwnership

/-! Dual-block destruction, the invalidated pointer and both
deallocation checks, in source order. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def freed (h : Heap K) (d : Tensor) := (h.retire d.dims).retire d.data

def released (h : Heap K) (d : Option Tensor) : Run (State K Pointer) Unit :=
  match d with
  | none => (((none,()),h),.halt (.trap .uninitialized))
  | some v =>
    if v.dims.id < h.next ∧
        h.table v.dims.id = some ⟨v.allocator,.index,v.dims.len⟩ ∧ v.dims.start = 0 then
      if v.data.id < (h.retire v.dims).next ∧
          (h.retire v.dims).table v.data.id = some ⟨v.allocator,.element,v.data.len⟩ ∧
          v.data.start = 0
      then (((none,()),freed h v),.next)
      else (((some v,()),h.retire v.dims),.halt (.trap .badControl))
    else (((some v,()),h),.halt (.trap .badControl))

def DeinitCorrect (proc : Method Pointer .unit) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Option Tensor),
    proc.body.exec p fuel f ((d,()),h) = released h d

theorem deinit_correct : DeinitCorrect deinit := by
  intro K p fuel f h d
  cases d with
  | none => rfl
  | some d =>
    simp only [deinit,released]
    rw [Code.exec]
    change Control.accept (some d,()) (h.free d.allocator .index d.dims) _ = _
    rw [Heap.free]
    split
    · rw [Control.accept_ok,Code.exec]
      change Control.accept (some d,()) ((h.retire d.dims).free d.allocator .element d.data) _ = _
      rw [Heap.free]
      split <;> rfl
    rfl

theorem deinit_owned (p fuel : ℕ) (f : Links K)
    (hs : h.owns d.allocator .index d.dims) (hv : h.owns d.allocator .element d.data) :
    deinit.run p fuel f (some d,()) h = (freed h d,.ok ()) := by
  have hr := hv.retire (hv.distinct hs (by decide))
  unfold Heap.owns at hs hr
  rw [Method.run,Code.run,deinit_correct,released,if_pos hs,if_pos hr]
  rfl

theorem Ready.deinit (a : Ready p h g owner ds d) (fuel : ℕ) (f : Links K) :
    Ten.deinit.run p fuel f (some d,()) g = (freed g d,.ok ()) :=
  deinit_owned p fuel f (a.allocated.symm ▸ a.dims) (a.allocated.symm ▸ a.data)

theorem no_reuse (h : Heap K) (d : Tensor) :
    (freed h d).valid .index d.dims = false ∧
      (freed h d).valid .element d.data = false := by
  refine ⟨?_,Heap.valid_retire _ _ rfl⟩
  simp [freed,Heap.valid,Heap.retire]

end Ten
end AtgCheck.Zig.Dense
