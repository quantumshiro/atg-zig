import AtgCheck.S16Scheme

/-! Recovery of every monomial coefficient from certified complex
approximations on all sheets. The measurable subset and points may
depend on the required accuracy. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor TensorRate.Copy MeasureTheory
variable {C : Rules K₀ n m b h W} {τ : K₀ →+* K} {σ : K →+* ℂ}
  {s : Sheets C (σ.comp τ)} {R : ℝ}

variable {A D₀ M u : ℝ} {d h₀ : ℕ} {P : Bound I}

theorem row (s : Sheets C (σ.comp τ)) (f : Family I K m D)
    (g : Scheme n (t*D*W)) (ok : ∀ i, s.disc.contains (g.point i))
    (j : Columns n b (t*D*W)) (i : Entries I t) :
    σ (coefficients C τ f t (j,i)) =
      ∑ k, multiplier s g ok (t*D) j k *
        ideal (evaluate σ (sampled s g ok k).x f) t i := by
  let z := fun u => roots s (g.point u) (ok u)
  let c := fun j => σ (coefficients C τ f t (j,i))
  refine (recover g z (fun u => s.distinct _ _) c j).trans ?_
  apply sum_congr rfl
  intro k _
  rw [multiplier,mul_assoc (inverse g _ _ _)]
  congr 1
  let p := sampled s g ok k
  have e := powered C τ f t σ p i
  have eq : p.a = g.point k.1 := s.base _ _ _
  rw [eq] at e
  exact e.symm

def Good (s : Sheets C (σ.comp τ)) (f : Family I K m D) (P : Bound I)
    (d h₀ : ℕ) (M u D₀ : ℝ) :=
  ∃ E : Set (Domain n), MeasurableSet E ∧ (∀ a ∈ E, s.disc.contains a) ∧
    1/2 ≤ s.disc.measure.real E ∧ ∀ a ∈ E, ∀ ha : s.disc.contains a, ∀ k,
      ∃ Y, Certified P d h₀ M Y u ∧
        fro (evaluate σ (s.point a ha k).x f - Y) ≤ (2:ℝ)^(-D₀)

theorem recovery [NumberField K] [Fintype I] {f : Family I K m D}
    (control : Control s R) (cheap : Good s f P d h₀ M u D₀)
    (weight : rowBits (t*D) W R ≤ A)
    (size : bits I + Height.size f + D*(R+volume m) ≤ A) :
    Prime.Recovery (Columns n b (t*D*W)) P d h₀ M u D₀ A (coefficients C τ f t) σ := by
  obtain ⟨E,hm,inside,mass,approx⟩ := cheap
  obtain ⟨g,mem,e⟩ := half s.disc E hm inside mass (t*D*W) control.base
  let ok := fun i => inside (g.point i) (mem i)
  let z := fun k => evaluate σ (sampled s g ok k).x f
  refine ⟨z,multiplier s g ok (t*D),row s f g ok,?_,?_,?_⟩
  · exact fun j i => (row_bound control g ok e j i).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) weight)
  · exact fun k => (evaluation f σ _ le_rfl control.nonneg
        (control.coord _ _ k.2)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) size)
  exact fun k => approx _ (mem k.1) _ k.2

end AtgCheck.Transfer.Chart
