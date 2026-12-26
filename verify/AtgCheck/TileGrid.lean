import AtgCheck.Tiling

/-! An extra coordinate gives the scale R^m independently of the
number m of port types, including zero. A full check box simplifies
the complement count and permits repeated physical sites. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

abbrev Axis (b : Bundle E) := Option (Port b)
abbrev Centers (b : Bundle E) (R : ℕ) := Axis b → Fin R
abbrev Checks (b : Bundle E) (R : ℕ) := Centers b (R+1)
abbrev Width (b : Bundle E) (R : ℕ) :=
  Fin (Fintype.card (Checks b R) - Fintype.card (Centers b R))

lemma complete {T C : Type} [Fintype T] [Fintype C] (f : T → C)
    (hf : Function.Injective f) :
    ∃ e : T ⊕ Fin (Fintype.card C - Fintype.card T) ≃ C, ∀ t, e (.inl t) = f t := by
  let s := Set.range f
  let l : T ≃ s := Equiv.ofInjective f hf
  have eq := Fintype.card_congr (Equiv.Set.sumCompl s)
  rw [Fintype.card_sum,← Fintype.card_congr l] at eq
  let r : Fin (Fintype.card C - Fintype.card T) ≃ ↥sᶜ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,← eq,Nat.add_sub_cancel_left])
  exact ⟨(Equiv.sumCongr l r).trans (Equiv.Set.sumCompl s),fun _ => rfl⟩

namespace GridBox
variable (b : Bundle E) (R : ℕ)

def step (i : Axis b) (t : Centers b R) (j : Axis b) : Fin (R+1) :=
  ⟨(t j).val + if i = j then 1 else 0,by have := (t j).isLt; split <;> omega⟩

lemma injective (i : Axis b) : Function.Injective (step b R i) := by
  intro x y eq
  funext j
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Fin.val (congrFun eq j))

def attach (i : Axis b) : Centers b R ⊕ Width b R ≃ Checks b R :=
  (complete _ (injective b R i)).choose

lemma attached (i) (t) : attach b R i (.inl t) = step b R i t :=
  (complete _ (injective b R i)).choose_spec _

def tiling : Tiling b (Centers b R) (Checks b R) (Width b R) where
  plug j i := attach b R (some ⟨j,i⟩)
  height j i t := (t (some ⟨j,i⟩)).val
  size := ⟨attach b R none⟩
  later j i i' t t' ne eq := by
    rw [attached,attached] at eq
    have e := congrArg Fin.val (congrFun eq (some ⟨j,i⟩))
    have d : (some (⟨j,i'⟩ : Port b)) ≠ some ⟨j,i⟩ := by simpa using ne
    simp only [step,d,↓reduceIte,add_zero] at e
    exact e.le

lemma card_centers : Fintype.card (Centers b R) = R^(Fintype.card (Port b)) * R := by
  simp [Centers,Axis,pow_succ]

lemma card_checks :
    Fintype.card (Checks b R) = (R+1)^(Fintype.card (Port b)) * (R+1) := card_centers _ _

end GridBox
end AtgCheck.Volume
