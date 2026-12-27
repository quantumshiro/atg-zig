import AtgCheck.TagRouteBlockSize

/-! The list contains enough complete packets for lifting. The packet size absorbs all lifted calls, and all end padding throughout the passes stays within the record budget. -/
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

namespace Valid
variable (e : Valid κ d t)
include e

lemma endPadding (k : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l →
      2*passes k g l*block l ≤ 2^g ∧ 2^l*packet d g ≤ 2^g := by
  filter_upwards [e.absorb (factor t k) d,e.absorb 4 (10*d),e.steps k,
    packet_upper e.positive,e.heights 6] with g a h v y p l w
  obtain ⟨s,r⟩ := p l w
  have upper (u : ℕ) (f : (u:ℝ) ≤ (2:ℝ)^(g-l)) : 2^l*u ≤ 2^g := by
    have z : u ≤ 2^(g-l) := by exact_mod_cast f
    apply (Nat.mul_le_mul_left (2^l) z).trans
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have step : 2 * block l = 2^l := by
    rw [block,← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [mul_right_comm,step]
  exact ⟨upper _ ((v l w).trans ((a l w).1.trans (a l w).2)),
    upper _ (y.trans ((h l w).1.trans (h l w).2))⟩

lemma spare (k : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l →
      8*passes k g l^8 ≤ packet d g := by
  have u := e.positive
  filter_upwards [separate (show d*(8:ℕ) < 10*d by norm_num;linarith)
    (8*(factor t k)^8) zero_lt_one,e.steps k] with g a s l w
  rw [Real.rpow_mul_natCast (by positivity),one_mul] at a
  have b := pow_le_pow_left₀ (by positivity) (s l w) 8
  rw [mul_pow] at b
  have c : 8*(passes k g l:ℝ)^8 ≤ packet d g := by linarith only [b,a,packet_lower d g]
  exact_mod_cast c

end Valid
end Scale

end AtgCheck.TagRoute
