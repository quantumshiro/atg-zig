import AtgCheck.S16CorrectedTrace

/-! The complete arithmetic part of finite-place transfer. No bound
on a local scalar or its denominator appears among the assumptions. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Prime
variable {R J : Type} [NormedField R] [IsUltrametricDist R]
variable {p : ℕ} {v : FinPlace K} {s : Finset (FinPlace K)}

variable [Fintype J] {p₀ : ℝ} {τ : Trace.Emb K}

structure Input (s : Finset (FinPlace K)) (p : ℕ) (p₀ H Q : ℝ)
    (X : I → ℂ) (x : I → K) (τ : Trace.Emb K) (V : ∀ v : s, I → Local v.val) : Prop where
  prime : p.Prime
  over : ∀ v ∈ s, v.resPrime.val = p
  height : Height.size x ≤ H
  special : fro (X - τ ∘ x) ≤ (2:ℝ)^(-(p₀^((5:ℝ)⁻¹)))
  finite : ∀ v : s, Height.bitsAt x (.fin v.val) ≤ H
  close : ∀ v : s, ∀ i, ‖atv v.val (x i) - V v i‖ ≤ (2:ℝ)^(-Q)

structure Budget (I : Type) (s : Finset (FinPlace K)) (p t q : ℕ) (p₀ H Q : ℝ) : Prop where
  hH : 0 ≤ H
  hQ : 0 ≤ Q
  hp : 0 ≤ p₀
  ht : 1 ≤ t
  hq : (q:ℝ) ≤ H
  disc : threshold K ≤ H
  format : bits I + 2 ≤ H
  plain : (t:ℝ)+(|bits I|+1)*t+q ≤ p₀^((5:ℝ)⁻¹)
  slack : (↑(t-1):ℝ)*H + q ≤ 2*Q/3
  gain : 7*t*H ≤ Multiplier.gain s * (Q/3-Real.logb 2 p)

theorem arithmetic {V : ∀ v : s, I → Local v.val} {c : s → J × Entries I t → K}
    (F : Framework P X w) (size : fro X ≤ (2:ℝ)^|bits I|)
    (data : Input s p p₀ H Q X x τ V) (budget : Budget I s p t q p₀ H Q)
    (cost : ∀ v, threshold K + q + Height.debt (c v) ≤ A)
    (basis : ∀ v : s, ∃ z : J → Local v.val,
      ∀ i, word t (V v) i = combine (atv v.val ∘ c v) z i) :
    ∃ (u : s → J → K) (G : Entries I t → ℂ),
      (∀ v, ∀ σ : Trace.Emb K, ∀ j, ‖σ (u v j)‖ ≤ (2:ℝ)^A) ∧
      (∀ i, DivBy (G i) q) ∧
      fro (ideal X t - (G + corrections s (fun v => combine (c v) (u v)))) ≤ Arch.loss K q := by
  have hi : H ≤ t*H := le_mul_of_one_le_left budget.hH (by exact_mod_cast budget.ht)
  have debt := (Height.debt_le x).trans data.height
  have pay : threshold K ≤ Multiplier.gain s * (Q/3-Real.logb 2 p) - 4*t*H - q -
      t * Height.debt x := by
    linarith only [hi,budget.gain,budget.disc,budget.hq,
      mul_le_mul_of_nonneg_left debt (Nat.cast_nonneg (α:=ℝ) t)]
  obtain ⟨ξ,f,a,b⟩ := Multiplier.finite (mk τ) s data.prime data.over
    (div_nonneg budget.hQ (by norm_num)) pay
  have arch := trace_error ξ τ budget.hH budget.hp budget.ht budget.hq
    (Arch.bulk_height data.height budget.format) (real_integer (Trace.entries F))
    size data.special budget.plain f
  have local_size (v : s) (i) : v.val.abv (x i) ≤ (2:ℝ)^H :=
    (Height.at_place x (.fin v.val) i).trans ((Height.exp x _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (data.finite v)))
  choose z hz using basis
  choose u hu here elsewhere using fun v : s => correction (z v) (hz v) (cost v)
    budget.hH budget.hQ (local_size v) (data.close v) (a _ v.property) budget.slack
  let D (v : s) := combine (c v) (u v)
  rw [corrections_eq D] at arch
  exact ⟨u,_,hu,grid (M:=D) here elsewhere (fun v hv i => clear i (b v hv)),arch⟩

end Prime
end AtgCheck.Transfer
