import AtgCheck.TagRoutePacket

/-! The number of least-significant-digit passes covers every address/time key of at most kg bits, with the stated O(g^d) overhead. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Scale
open StageDescent.Series
variable {κ d t v A B : ℝ} {g w r j b m h G : ℕ}

def factor (t : ℝ) (k : ℕ) := 12*(k+1)/t

lemma factor_pos (u : 0 < t) (k : ℕ) : 0 < factor t k := by unfold factor;positivity

lemma pass_pos (u : 0 < k) (e : 0 < g) (l : ℕ) : 0 < passes k g l := by
  unfold passes Packing.slots
  rw [if_neg (by positivity)]
  exact Nat.succ_pos _

lemma covers (k g : ℕ) (a : 3 ≤ l) : 2^(k*g) ≤ radix l ^ passes k g l := by
  rw [radix,← pow_mul,mul_comm (l/3)]
  exact Nat.pow_le_pow_right (by decide) (Packing.cover _ (by omega : 0 < l/3))

namespace Valid
variable (e : Valid κ d t)
include e

lemma steps (k : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l → (passes k g l:ℝ) ≤ factor t k*(g:ℝ)^d := by
  filter_upwards [e.heights 6,eventually_gt_atTop 0] with g a g₀ l z
  obtain ⟨u,v⟩ := a l z
  have h : passes k g l*l ≤ 6*((k+1)*g) := by
    have s : passes k g l*(l/3) ≤ k*g+l/3 := Packing.surplus _ _
    have b : l ≤ 6*(l/3) := by omega
    have c : l/3 ≤ g := by omega
    linarith only [Nat.mul_le_mul_left (passes k g l) b,s,c]
  have h' : (passes k g l:ℝ)*l ≤ 6*((k+1)*g) := by exact_mod_cast h
  have p := e.scale
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t/2*(g:ℝ)^(1-d))
  refine (mul_le_mul_of_nonneg_left z.1 (Nat.cast_nonneg _)).trans (h'.trans_eq ?_)
  have t' : (g:ℝ)^d * g^(1-d) = g := by
    rw [← Real.rpow_add (by positivity),show d+(1-d)=1 by ring,Real.rpow_one]
  unfold factor
  rw [mul_mul_mul_comm,t']
  field_simp
  norm_num

end Valid
end Scale

end AtgCheck.TagRoute
