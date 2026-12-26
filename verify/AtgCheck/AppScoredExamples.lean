import AtgCheck.AppScoredShear

/-! The two finite examples and their exact expectations.
This also records the strict finite gap at length one. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R]
  {ν : Measure E} {v : Columns K I R} (p : Price K E)


variable (r : Rates K E) (hr : r.d = dist) (law : Logistic ν)

include hr law in
theorem shear_limit (b : Four → Pos E) :
    ScoredLimit b (M (augment (shearMatrix K)) r b)
      (∫ z, shearMax (weights b z) ∂ν) := by
  simpa only [meanBasis,basisMax,shear_optimum] using
    (scored_exterior r hr law (augment_span (shearMatrix K)) b).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma pair_one (hp : p.d = dist) (x : E) :
    amount (ones K Bool) p (two 0 (x,0)) 1 = 0 := by
  let b : Bool → Pos E := two 0 (x,0)
  obtain ⟨k,h,e⟩ := best (determinant (ones K Bool)) p (fun i => (b i).1)
    (fun i => (b i).2) ((spanning _).mpr (ones_span _ _)) 1
  obtain ⟨a,rfl⟩ := pair_levels h
  have g : amount (ones K Bool) p b 1 = award (ones K Bool) p b 1 (pair_key a) := e
  rw [g,pair_award p hp]
  have co : Nat.choose 1 a.val = 1 := by fin_cases a <;> rfl
  simp [co]

include hr in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
lemma pair_lift :
    ∃ (F : Type) (_ : Field F) (q : Price F E), q.d = dist ∧
      ∀ b : Bool → Pos E, M (ones K Bool) r b = amount (ones F Bool) q b := by
  obtain ⟨F,_,σ,_,_,q,h⟩ := r.big
  refine ⟨F,_,q,(funext fun x => funext fun y => h.d x y).trans hr,fun b => ?_⟩
  rw [M_along σ _ _ _ h]
  have e : along σ (ones K Bool) = ones F Bool := by funext i u; simp [along,ones]
  rw [e]

include hr law in
theorem pair_gap {x : E} (hx : ‖x‖ = 1) :
    M (ones K Bool) r (two 0 (x,0)) 1 = 0 ∧
    meanBasis ν (ones K Bool) (ones_span K Bool) (two 0 (x,0)) = Real.log 2 := by
  obtain ⟨F,_,q,h,g⟩ := pair_lift r hr
  rw [g,pair_one q h]
  refine ⟨rfl,?_⟩
  have lim := (scored_exterior r hr law (ones_span K Bool) (two 0 (x,0))).2.1
  rw [g] at lim
  rw [tendsto_nhds_unique lim (amount_limit _ _ _ (ones_span F Bool)),← pair,scalar_unit q h hx]
  simp [softplus,one_add_one_eq_two]

end AtgCheck.Scored
