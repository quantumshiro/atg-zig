import AtgCheck.FeedbackBroadcast

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Multiplicative buckets using integer arithmetic. Within a dyadic
octave the interval width is 2^k/L, hence ρ=1/L is rational.
Zero forms its own bucket. -/

abbrev Bin (b L : ℕ) := Option (Fin b × Fin (2*L))

variable {b L x y : ℕ}

lemma in_range (x : ℕ) : x*L / 2^Nat.log 2 x < 2*L ∨ L = 0 := by
  by_cases h : L = 0
  · exact .inr h
  left
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  have u := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
    (Nat.pos_of_ne_zero h)
  rw [pow_succ] at u
  exact u.trans_eq (by ring)

def bin (l : 0 < L) (p : x < 2^b) : Bin b L :=
  if h : x = 0 then none else
    some (⟨Nat.log 2 x,Nat.log_lt_of_lt_pow h p⟩,
      ⟨x*L / 2^Nat.log 2 x,(in_range x).resolve_right l.ne'⟩)

lemma same (l : 0 < L) (p : x < 2^b) (q : y < 2^b)
    (h : bin l p = bin l q) : L*x ≤ (L+1)*y := by
  by_cases ex : x = 0
  · simp [ex]
  have ey : y ≠ 0 := by intro e; simp [bin,e,ex] at h
  simp only [bin,dif_neg ex,dif_neg ey,Option.some.injEq,Prod.mk.injEq] at h
  have a : Nat.log 2 x = Nat.log 2 y := congrArg Fin.val h.1
  have c : x*L / 2^Nat.log 2 x = y*L / 2^Nat.log 2 y := congrArg Fin.val h.2
  have i := Nat.lt_mul_div_succ (x*L) (by positivity : 0 < 2^Nat.log 2 x)
  rw [c, a, Nat.mul_succ] at i
  nlinarith only [i,Nat.mul_div_le (y*L) (2^Nat.log 2 y),Nat.pow_log_le_self 2 ey]

lemma ratio (l : 0 < L) (p : x < 2^b) (q : y < 2^b)
    (h : bin l p = bin l q) : (x:ℝ) ≤ (1+(L:ℝ)⁻¹)*y := by
  have le : (L:ℝ)*x ≤ (L+1:ℝ)*y := by exact_mod_cast same l p q h
  have hL : (0:ℝ) < L := by exact_mod_cast l
  field_simp
  linarith

theorem groups (I : Type) [Fintype I] (b L : ℕ) :
    Fintype.card (I → Bin b L) = (b*(2*L)+1)^Fintype.card I := by
  simp [Bin]

end Balance
end AtgCheck.Feedback
