import AtgCheck.TagRouteRack

/-! An explicit structural degree and a bound on physical slots follow from the predetermined group prefactor. The padded volume estimate adds over all parents. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

namespace Rack
variable (A : Rack n b h w)

lemma room {C s r : ℕ} (groups : Fintype.card A.Row * s ≤ (r+1)*n)
    (caps : ∀ i, A.cap i ≤ C*s) (width : w ≤ b) :
    (∑ i, A.cap i)*w ≤ (C*(r+1))*(n*b) := by
  have a := sum_le_card_nsmul univ A.cap _ fun i _ => caps i
  rw [card_univ,smul_eq_mul] at a
  have e : ∑ i, A.cap i ≤ (C*(r+1))*n := by
    linarith only [a,Nat.mul_le_mul_left C groups]
  exact (Nat.mul_le_mul e width).trans_eq (by ring)

theorem hardware {C d : ℕ} (large : 128 ≤ 2*h) (c : 0 < C)
    (caps : ∀ i, A.cap i ≤ C*(2*h*2^d)) :
    ∀ i, Nonempty (Compact.Banks (A.cap i) (2*h) (32*(C*2^d)) (2*h/16)) := by
  intro i
  exact Compactor.supply _ (by positivity) large ((caps i).trans_eq (by ring))

variable [Fintype I]

lemma total (B : I → Rack n b h w) (weight : (w:ℝ) ≤ t) :
    ((∑ i, (B i).enabled:ℕ):ℝ)*(2*h*w) ≤
      2*(∑ i, ∑ j, (((B i).segment j:ℝ)+t)) + Fintype.card I*(n*(b:ℝ)) := by
  have e := sum_le_sum (s:=univ) fun i _ => (B i).load weight
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at e
  push_cast at e ⊢
  rw [sum_mul]
  simpa [mul_assoc] using e

end Rack
end Packing

end AtgCheck.TagRoute
