import AtgCheck.TagRouteEndPadding

/-! Uniform construction of the actual delayed-sort plan at every admissible height and initial record count. The number of radix passes also serves as the lifting exponent bound. -/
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

abbrev Plan (d : ℝ) (k g l n : ℕ) :=
  Radix.Plan (block l) (packet d g) (radix l) n (passes k g l) l (passes k g l)

namespace Valid
variable (e : Valid κ d t)
include e

theorem schedule (u : 0 < k) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l → ∀ n, 2^g ≤ n → 2*n ≤ 2^(k*g) →
      Plan d k g l n := by
  filter_upwards [e.heights 6,e.endPadding k,e.overhead k,e.spare k,eventually_gt_atTop 0]
    with g a b c w g₀ l h n n₀ n₁
  have z := (a l h).1
  have y := b l h
  have base : 2 * block l = 2^l := by
    rw [block,← pow_succ',Nat.sub_add_cancel (by omega)]
  refine ⟨⟨block_pos l,packet_pos d g,pass_pos u g₀ l,c l h,y.1.trans n₀⟩,
    base,by omega,y.2.trans n₀,?_,w l h⟩
  exact (n₁.trans (covers k g (l:=l) (by omega))).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (show l/3 ≤ l by omega)) _)

lemma cost (g l : ℕ) (z : 0 < l) (h : window d t g l) :
    (width κ l:ℝ) ≤ (2*(2/t)^(1+κ))*(g:ℝ)^((1-d)*(1+κ)) := by
  have u := e.scale
  have a := e.exponent
  have l₀ : (1:ℝ) ≤ l := by exact_mod_cast z
  have x := Real.one_le_rpow l₀ (by positivity : 0 ≤ 1+κ)
  have b := Real.rpow_le_rpow (by positivity) h.2 (by positivity : 0 ≤ 1+κ)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)] at b
  unfold StageDescent.Series.width
  linarith only [b,x,Nat.ceil_lt_add_one (by positivity : 0 ≤ (l:ℝ)^(1+κ))]

end Valid
end Scale

end AtgCheck.TagRoute
