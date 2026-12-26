import AtgCheck.S16TraceBound

/-! A joint denominator clears every doubly indexed coefficient in
the first truncation. Integral perturbations of the target propagate
to the tensor power with no loss of precision. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
namespace Trace

open Tensor Tensor.Robust

variable {t k q : ℕ}

lemma corrected_local (x y : I → K) (v : FinPlace K)
    (h : ∀ i, v.abv (y i) ≤ Height.maximum x (.fin v))
    (z : Entries I t) :
    v.abv (Power.corrected t k x y z) ≤ Height.maximum x (.fin v)^t := by
  rw [Power.corrected,Power.truncate,Finset.sum_apply]
  apply (v.isNonarchimedean.apply_sum_le_sup (show (Power.small t k).Nonempty from
    ⟨∅,by simp⟩)).trans
  refine sup'_le _ _ ?_
  intro s _
  rw [Power.term,tensor,map_prod]
  apply (prod_le_prod (fun i _ => v.abv.nonneg _)
    (g:=fun _ => Height.maximum x (.fin v)) ?_).trans_eq (by simp)
  intro i _
  have hx : v.abv (x (z i)) ≤ Height.maximum x (.fin v) := Height.at_place x (.fin v) (z i)
  split
  · rw [Pi.sub_apply,sub_eq_add_neg]
    exact (v.isNonarchimedean _ _).trans (max_le (h _) (by simpa using hx))
  exact hx

lemma corrected_grid {x y : I → K} {ξ : K}
    (hy : ∀ v : FinPlace K, ∀ i, v.abv (y i) ≤ Height.maximum x (.fin v))
    (hz : ∀ v : FinPlace K, v.abv ξ ≤ (2:ℝ)^Height.radius x t q v)
    (z : Entries I t) :
    DivBy (trace ξ (Power.corrected t k x y) z) q :=
  grid _ _ (fun v i => Height.scaled x t q v (hz v) (corrected_local x y v (hy v) i)) z

omit [Fintype I] in
lemma congruent {X Y : I → ℂ}
    (hx : ∀ i, DivBy (X i) 0) (h : ∀ i, DivBy (Y i - X i) q)
    (z : Entries I t) :
    DivBy (ideal Y t z - ideal X t z) q := by
  have hy (i) : DivBy (Y i) 0 := by
    simpa using DivBy.add (DivBy.mono (h i) (by omega : (0:ℤ) ≤ q)) (hx i)
  let x := X ∘ z
  let y := Y ∘ z
  suffices ∀ s : Finset (Fin t),
      DivBy ((∏ i ∈ s, y i) - (∏ i ∈ s, x i)) q from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using DivBy.zero (q:ℤ)
  | @insert i s hi ih =>
    have u : DivBy (∏ i ∈ s, x i) 0 := by
      simpa using DivBy.prod (f:=x) (g:=fun _ => 0) (s:=s) (fun j _ => hx (z j))
    rw [prod_insert hi,prod_insert hi]
    rw [show ∀ a b c d : ℂ, a*b-c*d = a*(b-d)+(a-c)*d by intros;ring]
    apply DivBy.add
    · simpa [x,y] using (hy (z i)).mul ih
    simpa [x,y] using (h (z i)).mul u

lemma entries {X : I → ℂ} {w : ℝ} {P : Bound I} (F : Framework P X w) (i : I) :
    DivBy (X i) 0 := by
  simpa [ideal,tensor] using F.grid 1 (fun _ => i)

end Trace
end AtgCheck.Transfer
