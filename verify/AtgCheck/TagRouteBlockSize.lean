import AtgCheck.TagRoutePassBound

/-! The top radix and gap-insertion overhead fit in half a block, uniformly in l. Multiplying that overhead by all passes still costs o(1) of the available space. -/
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

lemma absorb (A x : ℝ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l →
      A*(g:ℝ)^x ≤ (2:ℝ)^(l-1-l/3) ∧ (2:ℝ)^(l-1-l/3) ≤ (2:ℝ)^(g-l) := by
  have u := e.scale
  filter_upwards [e.heights 6, exponential e.positiveTime
    (show 0<t/4 by positivity) A x] with g h p l w
  obtain ⟨z,a⟩ := h l w
  have step : (l:ℝ) ≤ 2*((l-1-l/3:ℕ):ℝ) := by exact_mod_cast (show l ≤ 2*(l-1-l/3) by omega)
  refine ⟨p.trans ?_,pow_le_pow_right₀ (by norm_num) (by omega)⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [step,w.1])

lemma overhead (k : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l →
      6*passes k g l*Radix.extra (radix l) (packet d g) ≤ block l := by
  have u := factor_pos e.scale k
  filter_upwards [e.absorb (72*factor t k) (d+10*d),e.steps k,
    packet_upper e.positive,e.heights 6,eventually_gt_atTop 0] with g a h v y p l w
  have bound := (a l w).1
  rw [Real.rpow_add (by positivity)] at bound
  have e' := mul_le_mul (h l w) v (by positivity) (by positivity)
  have b : 18*passes k g l*packet d g ≤ 2^(l-1-l/3) := by
    have q : 18*(passes k g l:ℝ)*packet d g ≤ (2:ℝ)^(l-1-l/3) := by
      linarith only [e',bound]
    exact_mod_cast q
  have q := Nat.mul_le_mul_right (radix l) b
  have f := (y l w).1
  have t : 2^(l-1-l/3)*radix l = block l := by
    rw [radix,← pow_add,Nat.sub_add_cancel (by omega),block]
  rw [t] at q
  have r : 1 ≤ radix l := radix_pos _
  unfold Radix.extra
  linarith only [q,Nat.mul_le_mul_left (passes k g l*packet d g) r]

end Valid
end Scale

end AtgCheck.TagRoute
