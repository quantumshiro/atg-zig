import AtgCheck.S16Lift

/-! Transfer a local approximation to the powered family before lifting
the scalars. The loss in the exponent is exactly (t−1)H. -/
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

variable {ξ : K} {V : I → Local v}

def word {F : Type} [CommMonoid F] (t : ℕ) (x : I → F) : Entries I t → F :=
  tensor (fun _ => x)

omit [Fintype I] in
lemma map_word {F L : Type} [CommRing F] [CommRing L] (σ : F →+* L)
    (x : I → F) (z : Entries I t) : σ (word t x z) = word t (σ ∘ x) z := by
  simp [word,tensor]

omit [Fintype I] in
lemma near (z : Entries I t) (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (hx : ∀ i, v.abv (x i) ≤ (2:ℝ)^H)
    (close : ∀ i, ‖atv v (x i) - V i‖ ≤ (2:ℝ)^(-Q))
    (hz : v.abv ξ ≤ (2:ℝ)^(Q/3))
    (slack : (↑(t-1):ℝ)*H + q ≤ 2*Q/3) :
    ‖atv v (ξ * word t x z) - atv v ξ * word t V z‖ ≤ v.abv (2^q) := by
  have b (i) : ‖V i‖ ≤ (2:ℝ)^H := by
    have e := (close i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : -Q ≤ H))
    simpa only [sub_sub_cancel] using minus
      ((norm_atv v (x i)).le.trans (hx i)) e
  have a := prod_error (x:=fun i => atv v (x (z i))) (y:=fun i => V (z i))
    (Real.one_le_rpow (by norm_num) hH) (fun i => (norm_atv ..).le.trans (hx (z i)))
    (fun i => b (z i)) (fun i => close (z i)) (by positivity) univ
  rw [map_mul,map_word,←mul_sub,norm_mul,norm_atv]
  apply (mul_le_mul hz a (norm_nonneg _) (by positivity)).trans
  apply le_trans _ (dyadic v q)
  rw [card_univ,Fintype.card_fin,←Real.rpow_mul_natCast (by norm_num),
    ←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma clear (z : Entries I t) (hz : v.abv ξ ≤ (2:ℝ)^Height.radius x t q v) :
    v.abv (ξ * word t x z) ≤ v.abv (2^q) := by
  apply Height.scaled _ _ _ _ hz
  rw [word,tensor,map_prod]
  apply (prod_le_prod (fun _ _ => v.abv.nonneg _)
    (fun i _ => Height.at_place x (.fin v) (z i))).trans_eq
  simp

variable [Fintype J] {c : J × Entries I t → K}

theorem correction (z : J → Local v)
    (basis : ∀ i, word t V i = combine (atv v ∘ c) z i)
    (budget : threshold K + q + Height.debt c ≤ A)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hx : ∀ i, v.abv (x i) ≤ (2:ℝ)^H)
    (close : ∀ i, ‖atv v (x i) - V i‖ ≤ (2:ℝ)^(-Q))
    (hz : v.abv ξ ≤ (2:ℝ)^(Q/3))
    (slack : (↑(t-1):ℝ)*H + q ≤ 2*Q/3) :
    ∃ u : J → K, (∀ σ : Trace.Emb K, ∀ j, ‖σ (u j)‖ ≤ (2:ℝ)^A) ∧
      (∀ i, v.abv (ξ * word t x i - combine c u i) ≤ v.abv (2^q)) ∧
      ∀ w : FinPlace K, w ≠ v → ∀ i, w.abv (combine c u i) ≤ w.abv (2^q) := by
  obtain ⟨u,size,r,other⟩ := lift c v (fun j => atv v ξ * z j) budget
  refine ⟨u,size,fun i => ?_,other⟩
  rw [←norm_atv,map_sub]
  apply triangle (near i hH hQ hx close hz slack)
  rw [norm_sub_rev,basis,combine,combine,mul_sum]
  simp_rw [←mul_assoc]
  exact r i

end Prime
end AtgCheck.Transfer
