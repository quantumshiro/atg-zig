import AtgCheck.TagRouteBranches

/-! Each cell starts with at most 2^(mng) local address guesses, also when the external tag is invalid. The independent histogram count induction starts from this exact bound. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open Digit Substitution
variable [Fintype I] [Fintype J] {U W K : Type} [Fintype U]

lemma formats (g : ℕ) (size : Fintype.card U = 2^g) :
    Fintype.card (J → Equiv.Perm U) ≤ 2^(Fintype.card J * 2^g * g) := by
  have e : Fintype.card (Equiv.Perm U) ≤ Fintype.card (U → U) :=
    Fintype.card_le_of_injective (fun z : Equiv.Perm U => ⇑z) (fun _ _ h => Equiv.ext (congrFun h))
  rw [Fintype.card_fun]
  refine (Nat.pow_le_pow_left e _).trans_eq ?_
  rw [Fintype.card_fun,size,← pow_mul,← pow_mul]
  congr 1
  ring

theorem limited (W K : Type) (p : Parameters) (cost w g : ℕ) (size : Fintype.card U = 2^g) :
    (prepare p I J U W K).Limited (Fintype.card J * 2^g) g cost w := by
  intro i
  simp only [Stage.size,Nat.zero_mul,Nat.add_zero]
  exact formats (J:=J) g size

end Call

end AtgCheck.TagRoute
