import AtgCheck.FeedbackPlan

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! After reassignment of whole rail intervals, messages contain both
free internal bits and checked copies of rail bits. Padded factor-pair
slots are forced to zero, including for self-pairs. -/

structure Pack (X : Type) (l : ℕ) where
  Bit : Type
  Moved : Type
  [finite : Fintype Bit]
  [moved : Fintype Moved]
  atBit : Bit ⊕ Moved ↪ Fin l
  read : X → Moved → Bool

attribute [instance] Pack.finite Pack.moved

namespace Pack
variable {X : Type} {l : ℕ} (p : Pack X l)

def legal (x : X) (w : Word l) :=
  (∀ i, w (p.atBit (.inr i)) = p.read x i) ∧
  ∀ i, i ∉ Set.range p.atBit → w i = false

def fromWord (w : Word l) (b : p.Bit) := w (p.atBit (.inl b))

def toWord (x : X) (b : p.Bit → Bool) : Word l :=
  Function.extend p.atBit (Sum.elim b (p.read x)) (fun _ => false)

theorem checked (x : X) (b : p.Bit → Bool) : p.legal x (p.toWord x b) := by
  constructor
  · intro i
    rw [toWord,p.atBit.injective.extend_apply]
    rfl
  intro i h
  exact Function.extend_apply' _ _ _ h

theorem unpad (x : X) (b : p.Bit → Bool) : p.fromWord (p.toWord x b) = b := by
  funext i
  rw [fromWord,toWord,p.atBit.injective.extend_apply]
  rfl

theorem canonical {x : X} {w : Word l} (h : p.legal x w) : p.toWord x (p.fromWord w) = w := by
  funext i
  by_cases e : i ∈ Set.range p.atBit
  · obtain ⟨b,rfl⟩ := e
    rw [toWord,p.atBit.injective.extend_apply]
    cases b with
    | inl => rfl
    | inr j => exact (h.1 j).symm
  exact ((p.checked _ _).2 i e).trans (h.2 i e).symm

def bijection (x : X) : (p.Bit → Bool) ≃ {w // p.legal x w} where
  toFun b := ⟨p.toWord x b,p.checked x b⟩
  invFun w := p.fromWord w.1
  left_inv := p.unpad x
  right_inv w := Subtype.ext (p.canonical w.2)

theorem sum (x : X) (f : (p.Bit → Bool) → ℝ) :
    ∑ w : Word l, (if p.legal x w then f (p.fromWord w) else 0) = ∑ b, f b := by
  rw [←sum_filter,sum_subtype _ (show ∀ w, w ∈ univ.filter (p.legal x) ↔ p.legal x w by simp)]
  exact Fintype.sum_equiv (p.bijection x).symm _ _ (fun _ => rfl)

theorem space : Fintype.card p.Bit + Fintype.card p.Moved ≤ l := by
  simpa using Fintype.card_le_of_injective p.atBit p.atBit.injective

end Pack
end AtgCheck.Feedback
