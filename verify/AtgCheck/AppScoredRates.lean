import AtgCheck.AppScoredBase

/-! Theorem B.1 over every field, with the exact finite error bound.
The same law works for all arrangements, scores and columns. -/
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


variable (r : Rates K E) (hr : r.d = dist)

include hr in
theorem flat_law : ∃! ρ : Measure E, Logistic ρ := by
  obtain ⟨_,_,_,_,_,q,h⟩ := r.big
  obtain ⟨s,_,hs,_⟩ := bracket q ((funext fun x => funext fun y => h.d x y).trans hr)
  obtain ⟨ρ,g⟩ := has_logistic s hs
  exact ⟨ρ,g,fun _ k => k.unique g⟩

include hr in
theorem scored_exterior (law : Logistic ν) (hv : spans v) (b : I → Pos E) :
    Integrable (basisMax v hv b) ν ∧ ScoredLimit b (M v r b) (meanBasis ν v hv b) := by
  obtain ⟨_,_,σ,_,_,q,h⟩ := r.big
  have hq : q.d = dist := (funext fun x => funext fun y => h.d x y).trans hr
  have hw := (spans_along σ v).mpr hv
  have f := scored_price q hq law hw b
  have g := (flat_expectation q hq law hw b).1
  have e : basisMax (along σ v) hw b = basisMax v hv b := by
    funext z
    simp only [basisMax,optimum,bases_along]
  rw [meanBasis,e,← M_along σ v r b h] at f
  rw [e] at g
  exact ⟨g,f⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
lemma rated_le (hv : spans v) (b : I → Pos E) {k : Degree I} (hk : Live (determinant v) n k) :
    rated v r b n k ≤ M v r b n := by
  obtain ⟨d,rfl⟩ := live_bound _ hk
  rw [M,dif_pos (tables_ne _ ((spanning v).mpr hv) n)]
  exact le_sup' (fun d => rated v r b n (lift d)) (mem_filter.mpr ⟨mem_univ _,hk⟩)

include hr in
theorem sector_price (law : Logistic ν) (hv : spans v) (b : I → Pos E) {k : Degree I}
    (hn : 0 < n) (hk : Live (determinant v) n k) :
    Real.log 2 * r (object (determinant v) (fun i => (b i).1) n k) ≤
      n * meanBasis ν v hv b - score (fun i => (b i).2) k :=
  le_sub_iff_add_le.mpr ((rated_le r hv b hk).trans
    (sub_nonneg.mp (((scored_exterior r hr law hv b).2.2 n hn).1)))

end AtgCheck.Scored
