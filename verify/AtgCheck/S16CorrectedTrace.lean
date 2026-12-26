import AtgCheck.S16PrimeTrace

/-! Restoring simultaneous divisibility of the trace at every finite
place, using one correction per selected place. -/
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


def shifted (s : Finset (FinPlace K)) (ξ : K) (U : I → K) (M : s → I → K) :=
  fun i => ξ * U i - ∑ v, M v i

def corrections (s : Finset (FinPlace K)) (M : s → I → K) : I → ℂ :=
  ∑ v, ∑ σ : Trace.Emb K, σ ∘ M v

omit [Fintype I] in
lemma corrections_eq (M : s → I → K) (ξ : K) (U : I → K) :
    Trace.trace ξ U = Trace.trace 1 (shifted s ξ U M) + corrections s M := by
  rw [Trace.trace_eq,Trace.trace_eq,corrections,sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  funext i
  simp [shifted,Finset.sum_apply]

omit [Fintype I] in
lemma remainder {M : s → I → K} {ξ : K} {U : I → K}
    (here : ∀ v : s, ∀ i, v.val.abv (ξ*U i - M v i) ≤ v.val.abv (2^q))
    (away : ∀ v : s, ∀ w : FinPlace K, w ≠ v.val → ∀ i, w.abv (M v i) ≤ w.abv (2^q))
    (other : ∀ w : FinPlace K, w ∉ s → ∀ i, w.abv (ξ*U i) ≤ w.abv (2^q))
    (w : FinPlace K) (i : I) :
    w.abv (shifted s ξ U M i) ≤ w.abv (2^q) := by
  have missing (d : Finset (↥s)) (out : ∀ v ∈ d, w ≠ v.val) :
      ‖atv w (∑ v ∈ d, M v i)‖ ≤ w.abv (2^q) := by
    rw [map_sum]
    apply add_many (w.abv.nonneg _)
    intro v hv
    rw [norm_atv]
    exact away v w (out v hv) i
  rw [←norm_atv,shifted]
  by_cases h : w ∈ s
  · let j : s := ⟨w,h⟩
    rw [←add_sum_erase _ _ (mem_univ j),←sub_sub,map_sub]
    apply minus
    · rw [norm_atv]
      exact here j i
    exact missing _ (fun v hv e => (mem_erase.mp hv).1 (Subtype.ext e.symm))
  rw [map_sub]
  exact minus ((norm_atv ..).le.trans (other w h i)) (missing _ (fun v _ e => h (e ▸ v.property)))

omit [Fintype I] in
theorem grid {M : s → I → K} {ξ : K} {U : I → K}
    (here : ∀ v : s, ∀ i, v.val.abv (ξ*U i - M v i) ≤ v.val.abv (2^q))
    (away : ∀ v : s, ∀ w : FinPlace K, w ≠ v.val → ∀ i, w.abv (M v i) ≤ w.abv (2^q))
    (other : ∀ w : FinPlace K, w ∉ s → ∀ i, w.abv (ξ*U i) ≤ w.abv (2^q))
    (i : I) :
    DivBy (Trace.trace 1 (shifted s ξ U M) i) q :=
  Trace.grid _ _ (fun w j => by rw [one_mul];exact remainder here away other w j) i

end Prime
end AtgCheck.Transfer
