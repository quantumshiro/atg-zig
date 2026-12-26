import AtgCheck.FeedbackCheap

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Activity flags free exactly the first l bits. Duplicate bits are
tested for equality and every other cell is fixed to zero. -/

structure Tape (l : ℕ) where
  capacity : ℕ
  size : ℕ
  room : l ≤ capacity
  twice : 2*capacity ≤ size

namespace Tape
variable {l : ℕ} (t : Tape l)

def first (i : Fin l) : Fin t.size :=
  ⟨i,by have := t.room; have := t.twice; omega⟩

def second (i : Fin l) : Fin t.size :=
  ⟨t.capacity+i,by have := t.room; have := t.twice; omega⟩

def encode (w : Word l) : Word t.size := fun i =>
  if h : i.val < l then w ⟨i,h⟩
  else if h : t.capacity ≤ i.val ∧ i.val < t.capacity+l then
    w ⟨i.val-t.capacity,by omega⟩ else false

def valid (v : Word t.size) :=
  (∀ i, v (t.second i) = v (t.first i)) ∧
  (∀ i : Fin t.size, l ≤ i.val → (i.val < t.capacity ∨ t.capacity+l ≤ i.val) → v i = false)

def decode (v : Word t.size) : Word l := v ∘ t.first

lemma left (w : Word l) (i : Fin l) : t.encode w (t.first i) = w i := by
  simp [encode,first]

lemma right (w : Word l) (i : Fin l) : t.encode w (t.second i) = w i := by
  have h : ¬t.capacity+i.val < l := by have := t.room; omega
  simp [encode,second,h]

theorem legal (w : Word l) : t.valid (t.encode w) := by
  refine ⟨fun i => (t.right w i).trans (t.left w i).symm,fun i h k => ?_⟩
  rw [encode,dif_neg (not_lt.mpr h),dif_neg (by omega)]

lemma recover {v : Word t.size} (h : t.valid v) : t.encode (t.decode v) = v := by
  funext i
  rw [encode]
  split
  · rfl
  next e =>
    split
    next g =>
      let j : Fin l := ⟨i.val-t.capacity,by omega⟩
      have h1 : t.second j = i := Fin.ext (Nat.add_sub_of_le g.1)
      exact (h.1 j).symm.trans (congrArg v h1)
    next g => exact (h.2 i (by omega) (by omega)).symm

def choices : Word l ≃ {v : Word t.size // t.valid v} where
  toFun w := ⟨t.encode w,t.legal w⟩
  invFun v := t.decode v.1
  left_inv w := funext (t.left w)
  right_inv v := Subtype.ext (t.recover v.2)

theorem sum (f : Word t.size → ℝ) :
    ∑ v ∈ univ.filter t.valid, f v = ∑ w : Word l, f (t.encode w) := by
  rw [sum_subtype _ (show ∀ v, v ∈ univ.filter t.valid ↔ t.valid v by simp)]
  exact (t.choices.sum_comp (fun v => f v.1)).symm

end Tape
end AtgCheck.Feedback
