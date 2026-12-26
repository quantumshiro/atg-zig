import AtgCheck.Accuracy
import AtgCheck.PerCopy

/-! The actual tensor powers and error hypotheses for Corollary 1.2. -/
noncomputable section
namespace AtgCheck.PerCopy
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology


variable {E K : Type} [RCLike K] (b : Bundle E)

def copies (n : ℕ) : Bundle E where
  J := Fin n × b.J
  A j := b.A j.2
  P j := b.P j.2
  loc j := b.loc j.2

lemma on {s : Finset E} (hb : b.On s) (n : ℕ) : (copies b n).On s :=
  fun j i => hb j.2 i

lemma size (n : ℕ) : bits (copies b n).Index = n * bits b.Index := by
  rw [Bundle.bits_index,Bundle.bits_index]
  change ∑ j : Fin n × b.J, (Fintype.card (b.P j.2) : ℝ) * bits (b.A j.2) = _
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin n, ∑ j : b.J, (Fintype.card (b.P j) : ℝ)*bits (b.A j)) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma weight (n : ℕ) (w : Finset E → ℝ) :
    (copies b n).charge w = n * b.charge w := by
  change ∑ j : Fin n × b.J, w (b.ends j.2) * bits (b.A j.2) = _
  rw [Fintype.sum_prod_type]
  simp [Bundle.charge]

lemma magnitude (n : ℕ) :
    fro ((copies b n).Y K) = fro (b.Y K)^n := by
  rw [Bundle.Y, Bundle.Y, fro_pi, fro_pi]
  change ∏ j : Fin n × b.J, fro (shared (b.P j.2) (b.A j.2) K) = _
  rw [Fintype.prod_prod_type]
  simp

structure Sequence (b : Bundle E) (K : Type) [RCLike K] where
  Z : ∀ n, (copies b n).Index → K
  L : ∀ n, (copies b n).Index → K
  G : ∀ n, (copies b n).Index → K
  B : ℕ → ℕ
  Q : ℕ → ℕ
  pos (n) : 0 < Q n
  eq (n) : (copies b n).Y K = Z n + L n + G n
  grid (n i) : Grid 2 (-(B n:ℤ)) (Z n i)
  high (n i) : Grid 2 (Q n) (G n i)
  small : Tendsto (fun n => fro (L n) / fro (b.Y K)^n) atTop (𝓝 0)
  sparse : Tendsto (fun n => (B n:ℝ) / Q n) atTop (𝓝 0)

end AtgCheck.PerCopy
