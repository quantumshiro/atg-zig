import AtgCheck.ProbeFrameWire

/-! Embedding both lists of positions in the surrounding stages. Distinctness is simultaneous over all tiles and all move numbers. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon
variable {A : Type} (F : Ribbon L) (low : Y ↪ B × A) (reg : L ≃ B × A)

def turn (a : R → B × A) (t : R × Fin N → F.Place) (b : R → B × A)
    (x : R × Fin (N+2)) : F.Inside B A :=
  Fin.cases (.inl (a x.1)) (fun u =>
    Fin.lastCases (.inr (.inr (b x.1))) (fun k => .inr (.inl (t (x.1,k)))) u) x.2

variable (a b : R → B × A) (t : R × Fin N → F.Place)

@[simp] lemma turn_first (i : R) : F.turn a t b (i,0) = .inl (a i) := by
  simp [turn]

@[simp] lemma turn_mid (i : R) (j : Fin N) :
    F.turn a t b (i,j.castSucc.succ) = .inr (.inl (t (i,j))) := by
  simp [turn]

@[simp] lemma turn_back (i : R) :
    F.turn a t b (i,(Fin.last N).succ) = .inr (.inr (b i)) := by
  simp only [turn,Fin.cases_succ,Fin.lastCases_last]

lemma blocks (j : Fin (N+2)) :
    j = 0 ∨ (∃ k : Fin N, j=k.castSucc.succ) ∨ j = (Fin.last N).succ := by
  induction j using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast j => exact Or.inr (Or.inl ⟨j,rfl⟩)

lemma turn_inj (h₁ : Function.Injective a) (h₂ : Function.Injective t)
    (h₃ : Function.Injective b) : Function.Injective (F.turn a t b) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ h
  rcases blocks j with rfl|⟨u,rfl⟩|rfl <;> rcases blocks y with rfl|⟨v,rfl⟩|rfl <;>
    simp only [turn_first,turn_mid,turn_back,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at h <;> try contradiction
  · rw [h₁ h]
  · have e := h₂ h
    cases e
    rfl
  · rw [h₃ h]

variable [Fintype A] [Fintype B]

lemma turn_block (a' b' : R → B × A) (t' : R × Fin N → F.Place)
    (h₁ : ∀ i, (a i).1 = (a' i).1) (h₂ : ∀ i, F.block (t i) = F.block (t' i))
    (h₃ : ∀ i, (b i).1 = (b' i).1) (i : R × Fin (N+2)) :
    (F.wrap low reg).block (F.turn a t b i) = (F.wrap low reg).block (F.turn a' t' b' i) := by
  obtain ⟨i,j⟩ := i
  rcases blocks j with rfl|⟨u,rfl⟩|rfl
  · rw [turn_first,turn_first]
    exact congrArg Sum.inl (h₁ i)
  · rw [turn_mid,turn_mid]
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (h₂ (i,u))
  · rw [turn_back,turn_back]
    exact congrArg (fun x => Sum.inr (Sum.inr x)) (h₃ i)

end Ribbon

end AtgCheck.Probe
