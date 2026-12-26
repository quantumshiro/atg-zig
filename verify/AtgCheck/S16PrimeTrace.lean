import AtgCheck.S16PrimeLocal

/-! Isolate the distinguished contribution with no selected
archimedean places, allowing finite denominators above the prime. -/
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

variable {ξ : K} {τ : Trace.Emb K} {B : ℝ}

lemma approximate {U : I → K} (ξ : K) (τ : Trace.Emb K) (hδ : 0 ≤ δ)
    (focus : ∀ σ : Trace.Emb K, ‖σ ξ - Trace.expected (mk τ) σ‖ ≤ (2:ℝ)^(-A))
    (bulk : ∀ σ : Trace.Emb K, fro (σ ∘ U) ≤ (2:ℝ)^B)
    (near : ∀ σ : Trace.Emb K, mk σ = mk τ → fro (X - σ ∘ U) ≤ δ) :
    fro (X - Trace.trace ξ U) ≤ (finrank ℚ K:ℝ)*(δ+(2:ℝ)^(-A)*2^B) := by
  have empty (σ : Trace.Chosen (∅ : Finset (InfinitePlace K))) : False :=
    notMem_empty _ σ.property
  have e := Trace.bound (s:=∅) (ι:=mk τ) (b:=0) (e:=0) (fun _ => 0)
    (by simp) (by positivity) le_rfl (by positivity) hδ le_rfl
    (fun σ => focus σ.val) (fun σ => (empty σ).elim) bulk near (fun σ => (empty σ).elim)
  simpa using e

lemma trace_error (ξ : K) (τ : Trace.Emb K) {p₀ : ℝ}
    (hH : 0 ≤ H) (hp : 0 ≤ p₀) (ht : 1 ≤ t) (hq : (q:ℝ) ≤ H)
    (hx : Arch.Bulk x H) (real : conjugated X = X)
    (size : fro X ≤ (2:ℝ)^|bits I|) (special : fro (X - τ ∘ x) ≤ (2:ℝ)^(-(p₀^((5:ℝ)⁻¹))))
    (plain : (t:ℝ)+(|bits I|+1)*t+q ≤ p₀^((5:ℝ)⁻¹))
    (focus : ∀ σ : Trace.Emb K, ‖σ ξ - Trace.expected (mk τ) σ‖ ≤ (2:ℝ)^(-(4*t*H))) :
    fro (ideal X t - Trace.trace ξ (word t x)) ≤ Arch.loss K q := by
  have a (σ : Trace.Emb K) : fro (σ ∘ word t x) ≤ (2:ℝ)^(2*t*H) := by
    have u := Arch.global (t:=t) (k:=0) hx hx σ
    rw [Power.plain] at u
    exact u
  have b (σ : Trace.Emb K) (e : mk σ = mk τ) :
      fro (ideal X t - σ ∘ word t x) ≤ (2:ℝ)^(-(q:ℝ)) := by
    rw [show σ ∘ word t x = ideal (σ ∘ x) t from funext (map_word σ x)]
    exact (Arch.plain t size (conjugates e.symm special real) (abs_nonneg _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  apply (approximate ξ τ (by positivity) focus a b).trans
  have hi : H ≤ t*H := le_mul_of_one_le_left hH (by exact_mod_cast ht)
  rw [← Real.rpow_add (by norm_num)]
  have c : (2:ℝ)^(-(4*t*H)+2*t*H) ≤ 2^(-(q:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith [show 0 < (2:ℝ)^(-(q:ℝ)) by positivity])
    (Nat.cast_nonneg _)

end Prime
end AtgCheck.Transfer
