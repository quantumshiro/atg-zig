import AtgCheck.S16Trace

/-! A trace approximation lemma with separate losses for the distinguished
conjugates, unselected places and the approximation at the chosen places. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
namespace Trace


variable {s : Finset (InfinitePlace K)} {ι : InfinitePlace K}
variable {U : I → K} {Y : I → ℂ} {ξ : K} {a b B δ e : ℝ}

omit [NumberField K] in
lemma rest_term (σ : Rest s)
    (h : ‖σ.val ξ - expected ι σ.val‖ ≤ a)
    (hU : fro (σ.val ∘ U) ≤ B) (hd : 0 ≤ δ)
    (hY : mk σ.val = ι → fro (Y - σ.val ∘ U) ≤ δ) :
    fro (expected ι σ.val • Y - σ.val ξ • (σ.val ∘ U)) ≤ δ + a*B := by
  have f : fro (expected ι σ.val • (Y - σ.val ∘ U)) ≤ δ := by
    by_cases p : mk σ.val = ι
    · exact (times (expected_bound ι _) (hY p)).trans_eq (one_mul _)
    simpa [expected,focus,p,fro_norm] using hd
  rw [norm_sub_rev] at h
  have eq : expected ι σ.val • Y - σ.val ξ • (σ.val ∘ U) =
      expected ι σ.val • (Y - σ.val ∘ U) +
        (expected ι σ.val - σ.val ξ) • (σ.val ∘ U) := by
    rw [smul_sub,sub_smul]
    abel
  rw [eq]
  exact (plus ..).trans (add_le_add f (times h hU))

lemma sum_bound {J : Type} [Fintype J] {X : J → I → ℂ} {C : ℝ}
    (countJ : Fintype.card J ≤ finrank ℚ K)
    (hc : 0 ≤ C) (h : ∀ σ, fro (X σ) ≤ C) :
    fro (∑ σ, X σ) ≤ (finrank ℚ K:ℝ)*C := by
  apply (fro_sum ..).trans
  apply (sum_le_sum (fun σ _ => h σ)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast countJ) hc

theorem bound (Z : Chosen s → I → ℂ)
    (hout : ι ∉ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ e)
    (r : ∀ σ : Rest s, ‖σ.val ξ - expected ι σ.val‖ ≤ a)
    (c : ∀ σ : Chosen s, ‖σ.val ξ‖ ≤ b)
    (hU : ∀ σ : Emb K, fro (σ ∘ U) ≤ B)
    (hY : ∀ σ : Emb K, mk σ = ι → fro (Y - σ ∘ U) ≤ δ)
    (hZ : ∀ σ, fro (σ.val ∘ U - Z σ) ≤ e) :
    fro (Y - (trace ξ U + ∑ σ : Chosen s, (-σ.val ξ) • Z σ)) ≤
      (finrank ℚ K:ℝ)*(δ + a*B + b*e) := by
  have p := sum_bound (count_rest s) (show 0 ≤ δ + a*B by positivity)
    (fun σ => rest_term σ (r σ) (hU σ.val) hd (hY σ.val))
  have q := sum_bound (count s) (show 0 ≤ b*e by positivity)
    (fun σ => times (c σ) (hZ σ))
  simp_rw [smul_sub] at q
  rw [sum_sub_distrib,identified ι s hout] at p
  rw [sum_sub_distrib] at q
  simp_rw [trace_eq,neg_smul,sum_neg_distrib]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun σ : Emb K => mk σ ∈ s)]
  rw [show ∀ a b c d : I → ℂ, a - (b + c + -d) = (a - c) + -(b - d) by
      intros; abel, mul_add]
  apply (plus ..).trans (add_le_add p ?_)
  rw [fro_norm,WithLp.toLp_neg,norm_neg,←fro_norm]
  exact q

end Trace
end AtgCheck.Transfer
