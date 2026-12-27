import AtgCheck.PacketWindow

/-! Cost of a power-of-two short trace in (11.2). The RAM is
simulated on the host, but the model counts large word operations
and includes regular and cross-packet Batcher layers. -/
namespace AtgCheck.Packets
open Feedback Finset
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
variable {a b h r n t k : ℕ}

def count (a b : ℕ) := 2^a * (6 + 2*(a+b)^2)

theorem visits (a b : ℕ) :
    2^a * (6 + 2*(Batcher.layers (a+b)).length) ≤ count a b := by
  unfold count
  have := Batcher.length_layers (a+b)
  exact Nat.mul_le_mul_left _ (by omega)

lemma rounding (h n t : ℕ) (ht : 0 < t) (freq : h < 200*t*r)
    (vol : t*2^a ≤ t+2*n) :
    h*2^a ≤ h+400*n*r := by
  by_cases e : 2^a ≤ 1
  · exact (Nat.mul_le_mul_left h e).trans (by simp)
  apply Nat.le_of_mul_le_mul_left _ ht
  have b := Nat.mul_le_mul_left h vol
  have d := Nat.mul_le_mul_right (2*n) freq.le
  linarith only [b,d]

structure Fit (h r n a b : ℕ) : Prop where
  small : 100*2^b*r ≤ h
  largest : h < 200*2^b*r
  pad : 2^b*2^a ≤ 2^b+2*n

theorem Fit.size (f : Fit h r n a b) :
    h*count a b ≤ (h+400*n*r)*(6+2*(a+b)^2) := by
  rw [count,←mul_assoc]
  exact Nat.mul_le_mul_right _ (rounding _ _ _ (by positivity) f.largest f.pad)

lemma advice (h k : ℕ) (ok : k+h ≤ 2^h/2) :
    2^k*2^h ≤ 2^(2^h/2) := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) ok

/-- Forming a complete common table, including answers with h bits. -/
theorem table (h f : ℕ) (key : f+h ≤ 2^h/2) (bits : Fin (2^f) → ℕ)
    (cap : ∀ i, bits i ≤ 2^h) : ∑ i, bits i ≤ 2^(2^h/2) := by
  have t := Finset.sum_le_sum (s:=univ) fun i _ => cap i
  simpa using t.trans (by simpa using advice h f key : (∑ _ : Fin (2^f), 2^h) ≤ 2^(2^h/2))

/-- Both the record length and the padded height are at most c
times log h. Use the cap L and at most 2L rows. -/
theorem short {c L u : ℕ} (q : Fit h r n a b)
    (traces : n ≤ 2*L) (word : r ≤ c*u) (height : a+b ≤ c*u) :
    h*count a b ≤ (h+800*L*(c*u))*(6+2*(c*u)^2) := by
  apply q.size.trans
  refine Nat.mul_le_mul (Nat.add_le_add_left ?_ _) (Nat.add_le_add_left ?_ _)
  · have t := Nat.mul_le_mul traces word
    linarith only [t]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left height _)

end AtgCheck.Packets
