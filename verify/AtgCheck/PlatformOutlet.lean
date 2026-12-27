import AtgCheck.PlatformMount
import Mathlib.Combinatorics.Pigeonhole

/-! Read a bit of an allocated tape at its actual worker. Select one
worker with enough tape positions to receive a whole report. The indices
need not be adjacent and no change to the routing permutation is needed. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Balance.Messages Finset
open scoped Classical

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ}
  (u : Board frame (b.controller n) ((h n)^2) (T n))
  {I : Type} [Fintype I] {j : b.Table I n} (x : b.Assignment j)
  (ok : b.Aligned n) (π : Equiv.Perm frame.Index) (locality : frame.layout.Local frame.layout π)

def outlet (p : Fin x.length) : Fin (T n) × Fin u.bucket :=
  let z := (split _ _ (intervals (j.full x.owner x.rails (b.Q n)) (b.Q n)).1).symm p
  position u x ok (x.slots.tape.first z.1,z.2)

def contact (p : Fin x.length) : Fin u.pins :=
  Fin.natAdd u.rails (Fin.natAdd ((h n)^2) (outlet u x ok p).2)

theorem read (q a) (z : Word x.length) (p : Fin x.length) :
    (output u x ok π locality).visible q (outlet u x ok p).1 a z (contact u x ok p) = z p := by
  obtain ⟨⟨i,r⟩,rfl⟩ := (split _ _ (intervals (j.full x.owner x.rails (b.Q n)) (b.Q n)).1).surjective p
  simp only [Output.visible,Board.localPins,contact,Fin.append_right,outlet,Equiv.symm_apply_apply]
  exact (copies u x ok π locality z i r).1

structure Cluster (u : Board frame (b.controller n) ((h n)^2) (T n))
    (x : b.Assignment j) (ok : b.Aligned n) (R : Type) where
  owner : Fin (T n)
  index : R ↪ Fin x.length
  same : ∀ r, (outlet u x ok (index r)).1 = owner

theorem cluster (R : Type) [Fintype R] (enough : T n * Fintype.card R ≤ x.length) :
    Nonempty (Cluster u x ok R) := by
  let f := fun p => (outlet u x ok p).1
  let : Nonempty (Fin (T n)) := ⟨⟨0,Tpos⟩⟩
  obtain ⟨i,hi⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (n:=Fintype.card R) (by simpa using enough)
  let S := univ.filter fun p => f p = i
  have hR : Fintype.card R ≤ Fintype.card S := by simpa only [Fintype.card_coe] using hi
  let e := (Function.Embedding.nonempty_of_card_le hR).some
  exact ⟨⟨i,e.trans (Function.Embedding.subtype _),fun r => (mem_filter.mp (e r).property).2⟩⟩

end AtgCheck.Feedback.Bridge.Dispatch
