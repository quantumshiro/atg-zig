import AtgCheck.ProbeRibbon

/-! Enclosing an old network by two outer stages. The maps on labels only depend on the radix order. No input matching is used to define a cable. -/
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

abbrev Inside (F : Ribbon L) (B A : Type) := (B × A) ⊕ F.Place ⊕ (B × A)

def fromInner : L ⊕ F.Place → Y ⊕ F.Inside B A
  | .inl l => .inr (.inl (reg l))
  | .inr u => .inr (.inr (.inl u))

def toInner : L ⊕ F.Place → Y ⊕ F.Inside B A
  | .inl l => .inr (.inr (.inr (reg l)))
  | .inr u => .inr (.inr (.inl u))

def outlet : Y ⊕ F.Cable ⊕ Y → Y ⊕ F.Inside B A
  | .inl y => .inl y
  | .inr (.inl c) => F.fromInner reg (F.source c)
  | .inr (.inr y) => .inr (.inr (.inr (low y)))

def inlet : Y ⊕ F.Cable ⊕ Y → Y ⊕ F.Inside B A
  | .inl y => .inr (.inl (low y))
  | .inr (.inl c) => F.toInner reg (F.target c)
  | .inr (.inr y) => .inl y

lemma from_inner : Function.Injective (F.fromInner (Y:=Y) reg) := by
  rintro (u|u) (v|v) h <;> simp_all [fromInner]

lemma to_inner : Function.Injective (F.toInner (Y:=Y) reg) := by
  rintro (u|u) (v|v) h <;> simp_all [toInner]

lemma outlet_inj : Function.Injective (F.outlet low reg) := by
  rintro (u|u|u) (v|v|v) h
  · simp_all [outlet]
  · simp [outlet] at h
    cases e : F.source v <;> simp [e,fromInner] at h
  · contradiction
  · simp [outlet] at h
    cases e : F.source u <;> simp [e,fromInner] at h
  · rw [F.starts (F.from_inner reg h)]
  · simp [outlet] at h
    cases e : F.source u <;> simp [e,fromInner] at h
  · contradiction
  · simp [outlet] at h
    cases e : F.source v <;> simp [e,fromInner] at h
  · simp_all [outlet]

lemma inlet_inj : Function.Injective (F.inlet low reg) := by
  rintro (u|u|u) (v|v|v) h
  · simp_all [inlet]
  · cases e : F.target v <;> simp [inlet,e,toInner] at h
  · contradiction
  · cases e : F.target u <;> simp [inlet,e,toInner] at h
  · rw [F.ends (F.to_inner reg h)]
  · cases e : F.target u <;> simp [inlet,e,toInner] at h
  · contradiction
  · cases e : F.target v <;> simp [inlet,e,toInner] at h
  · simp_all [inlet]

variable [Fintype A] [Fintype B]

def lengths (B A : Type) [Fintype A] : B ⊕ F.Group ⊕ B → ℕ
  | .inl _ => Fintype.card A
  | .inr (.inl g) => F.size g
  | .inr (.inr _) => Fintype.card A

def packEdges (B A : Type) [Fintype A] : B × A ≃ Slot (fun _ : B => Fintype.card A) :=
  ((Equiv.refl B).prodCongr (Fintype.equivFin A)).trans (Equiv.sigmaEquivProd B _).symm

def pack (B A : Type) [Fintype A] : F.Inside B A ≃ Slot (F.lengths B A) :=
  ((packEdges B A).sumCongr
    ((F.index.sumCongr (packEdges B A)).trans
      (Equiv.sumSigmaDistrib (fun i : F.Group ⊕ B => Fin (F.lengths B A (.inr i)))).symm)).trans
    (Equiv.sumSigmaDistrib (fun i => Fin (F.lengths B A i))).symm

def wrap : Ribbon Y where
  Group := B ⊕ F.Group ⊕ B
  finite := inferInstance
  size := F.lengths B A
  Place := F.Inside B A
  index := F.pack B A
  Cable := Y ⊕ F.Cable ⊕ Y
  source := F.outlet low reg
  target := F.inlet low reg
  starts := F.outlet_inj low reg
  ends := F.inlet_inj low reg

lemma wrap_bus :
    (F.wrap low reg).bus = Fintype.card B * Fintype.card A + (F.bus +
      Fintype.card B * Fintype.card A) := by
  change (∑ i : B ⊕ F.Group ⊕ B, F.lengths B A i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [lengths,bus]

lemma wrap_balanced {l u : ℕ} (h : F.Balanced l u) (h₁ : l ≤ Fintype.card A)
    (h₂ : Fintype.card A ≤ u) : (F.wrap low reg).Balanced l u := by
  rintro (x|x|x)
  exact ⟨h₁,h₂⟩
  exact h x
  exact ⟨h₁,h₂⟩

lemma bridge {x y : L ⊕ F.Place} (e : F.wire x y) :
    (F.wrap low reg).wire (F.fromInner reg x) (F.toInner reg y) := by
  obtain ⟨u,rfl,rfl⟩ := e
  exact ⟨.inr (.inl u),rfl,rfl⟩

end Ribbon

end AtgCheck.Probe
