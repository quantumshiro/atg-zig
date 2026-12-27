import AtgCheck.TagRouteBudget

/-! Sum the costs of independently chosen spectral functionals under the strict between-layer length threshold. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open Substitution

namespace Budget
variable {p : Parameters} (B : Budget p l) [Fintype I]

lemma bill (R : I → Meter l) (x : I → ℝ) (v : ℝ)
    (cap : ∀ i, x i ≤ B.cost (R i) / B.M + v) (cheap : B.discard (Meter.join R))
    (fee : Fintype.card I * v ≤ p.U/(2*(B.M:ℝ))) :
    ∑ i, x i ≤ 2*B.reserve - p.U/(2*(B.M:ℝ)) := by
  have radius : 0 < (B.M:ℝ) := Nat.cast_pos.mpr B.radius
  have q : ∑ i, B.cost (R i) = B.cost (Meter.join R) := by
    simp only [cost,Meter.join,Nat.cast_sum,sum_div]
  have r := (div_lt_div_of_pos_right cheap radius)
  unfold K at r
  refine (sum_le_sum (s:=univ) fun i _ => cap i).trans ?_
  rw [sum_add_distrib,← sum_div,q,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add r.le fee).trans ?_
  field_simp
  linarith

end Budget

end AtgCheck.TagRoute
