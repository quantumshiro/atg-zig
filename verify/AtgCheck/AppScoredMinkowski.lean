import AtgCheck.AppScoredCompact
import Mathlib.Analysis.Convex.Topology

/-! Lemmas B.4 and B.5 for arbitrary compact bodies. The common
summand formula in fact holds for every nonempty compact summand. -/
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

variable [Fintype I] [Fintype R] {v : Columns K I R}
  {P Q : I → Set (Pos E)} {U : I → Finset (Pos E)} {ε : ℝ}

variable [LinearOrder R] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} (p : Price K E) (hp : p.d = dist) (law : Logistic ν) (hv : spans v)


variable {C : Set (Pos E)}

def scalarBody (p : Price K E) (C : Set (Pos E)) :=
  bodyValue p (ones K Unit) (fun _ => C)

lemma max_one (K : Type) [Field K] (w : Unit → ℝ) :
    optimum (ones K Unit) (ones_span K Unit) w = w () := by
  obtain ⟨e,_,h⟩ := attained_basis (ones_span K Unit) w
  simpa [total] using h

include hp law in
theorem compact_scalar (h : Body C) : scalarBody p C = ∫ z, height C z ∂ν := by
  rw [scalarBody,compact_formula p hp law (ones_span K Unit) (fun _ => h)]
  simp only [bodyMean,bodyMax,max_one]

include hp law hv

theorem compact_mono (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i)) (sub : ∀ i, P i ⊆ Q i) :
    bodyValue p v P ≤ bodyValue p v Q := by
  rw [compact_formula p hp law hv h, compact_formula p hp law hv g]
  exact integral_mono (bodyMax_int hv law h) (bodyMax_int hv law g) (bodyMax_mono hv h g sub)

theorem compact_add_le (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i)) :
    bodyValue p v (fun i => plus (P i) (Q i)) ≤ bodyValue p v P + bodyValue p v Q := by
  have u := fun i => (h i).plus (g i)
  rw [compact_formula p hp law hv h, compact_formula p hp law hv g,compact_formula p hp law hv u]
  have x := bodyMax_int hv law h
  have y := bodyMax_int hv law g
  unfold bodyMean
  rw [← integral_add' x y]
  refine integral_mono (bodyMax_int hv law u) (x.add y) (fun z => ?_)
  simp only [bodyMax,fun i => height_plus (h i) (g i) z, Pi.add_apply]
  exact optimum_add hv _ _

theorem compact_common (h : ∀ i, Body (P i)) (g : Body C) :
    bodyValue p v (fun i => plus (P i) C) =
      bodyValue p v P + Fintype.card R * scalarBody p C := by
  have u := fun i => (h i).plus g
  rw [compact_formula p hp law hv h,compact_formula p hp law hv u,compact_scalar p hp law g]
  have eq (z : E) : bodyMax hv (fun i => plus (P i) C) z =
      bodyMax hv P z + Fintype.card R * height C z := by
    simp only [bodyMax,fun i => height_plus (h i) g z]
    exact optimum_shift hv _ _
  rw [bodyMean,funext eq,integral_add (bodyMax_int hv law h)
    ((g.integrable law).const_mul _),integral_const_mul]
  rfl

omit hp law hv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma height_hull_le (h : Body C) (z : E) {q : Pos E} (hq : q ∈ convexHull ℝ C) :
    pay q z ≤ height C z := by
  have l : IsLinearMap ℝ (fun x : Pos E => pay x z) :=
    ⟨fun x y => pay_add x y z, fun a x => by simp [pay,inner_smul_right,mul_add]⟩
  exact convexHull_min (t := {x | pay x z ≤ height C z}) (fun _ hx => h.le hx z)
    (convex_halfSpace_le l _) hq

theorem compact_hull (u : ∀ i, (U i).Nonempty) :
    bodyValue p v (fun i => convexHull ℝ (U i : Set (Pos E))) = cost p (lines v U) := by
  have h := fun i => finite_body (u i)
  have g (i) : Body (convexHull ℝ (U i : Set (Pos E))) :=
    ⟨(U i).finite_toSet.isCompact_convexHull ℝ,(h i).ne.mono (subset_convexHull ℝ _)⟩
  have e (i) (z : E) : height (convexHull ℝ (U i : Set (Pos E))) z =
      height (U i : Set (Pos E)) z := by
    obtain ⟨x,hx,f⟩ := (g i).peak z
    obtain ⟨y,hy,t⟩ := (h i).peak z
    exact le_antisymm (f.trans_le (height_hull_le (h i) z hx))
      (t.trans_le ((g i).le (subset_convexHull ℝ _ hy) z))
  rw [compact_formula p hp law hv g,polytope_mean p hp law hv u]
  simp only [bodyMean,bodyMax,e]

end AtgCheck.Scored
