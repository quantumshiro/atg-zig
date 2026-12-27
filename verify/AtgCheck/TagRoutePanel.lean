import AtgCheck.TagRouteLocalMatrix

/-! For a given histogram one order label per transmitted word suffices. Paid links and the entire word alphabet are both charged, while new variable demands remain open. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {Q : Cut p A} {c : Q.op.Choice}

abbrev Orders (Q : Cut p A) (c : Q.op.Choice) := ↥(Q.op.fiber c.val)

structure Panel (Q : Cut p A) (c : Q.op.Choice) (B : Cable k) where
  gate : Orders Q c → Matrix A B
  correct : ∀ w i, eval (gate w).table B.delta i =
    Q.spare i * Q.op.tray.sumBits w.val (Q.place i)

namespace Panel
variable (R : Panel Q c B)

def table := ∑ w, (R.gate w).table

lemma realizes : Q.realizes c R.table := by
  intro i
  rw [table,eval]
  simp only [Finset.sum_apply,sum_mul]
  rw [sum_comm]
  change (∑ w, eval (R.gate w).table B.delta i) = _
  rw [Blocks.weight,← sum_attach (Q.op.fiber c.val),mul_sum]
  exact sum_congr rfl fun w _ => R.correct w i

lemma mass (words : Fintype.card (Orders Q c) ≤ 2^n)
    (bits : ∀ w, (R.gate w).bits ≤ m) :
    Kernel.mass R.table (n+m) := by
  apply collect words
  intro w i
  exact ((R.gate w).bounded i).trans
    (pow_le_pow_right₀ (by norm_num) (bits w))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

lemma price (words : Fintype.card (Orders Q c) ≤ 2^n)
    (sites : ∀ w, (R.gate w).situated φ)
    (cost : ∀ w, (R.gate w).paid.cost φ ≤ u) :
    Frame.cost ((A.layout φ).prod (B.layout φ)) (value R.table) (u+2*k*n) := by
  apply Kernel.sum φ _ words
  · exact fun w q => ((R.gate w).price (sites w) q).mono (cost w)
  exact ((A.layout φ).supp_prod (B.layout φ)).trans (Set.union_subset
    (A.support φ) (B.support φ))

end Panel
end Kernel

end AtgCheck.TagRoute
