import AtgCheck.S16Model

/-! Theorems 16.7–16.9 directly on multivariate polynomial input
and monic charts. The local and complex hypotheses refer only to
original specializations. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open Growth Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t D d h₀ : ℕ → ℕ} {p H Q M : ℕ → ℝ}

open Growth Arith
variable {s : ∀ i, Finset (FinPlace (K i))} {r B : ℕ}

variable {n m b h : ℕ}

namespace MonicChart
open TensorRate TensorRate.Copy Schanuel TensorPrice
variable {K₀ : Type} [Field K₀] [NumberField K₀] {C : MonicChart K₀ n m b}
    {T : ∀ i, Model C (I i) (K i) (s i)} {X : ∀ i, I i → ℂ}
    {P : ∀ i, Bound (I i)} {w : ℕ → ℝ}


def ArbitrarilyAccurate (J : Scale) (U : ∀ σ : K₀ →+* ℂ, Region C σ)
    (T : ∀ i, Model C (I i) (K i) (s i)) (P : ∀ i, Bound (I i))
    (d h₀ : ℕ → ℕ) (M w g Q : ℕ → ℝ) :=
  ∀ C₀ : ℕ, ∃ e ≥ C₀, ∀ᶠ i in atTop,
    Useful U (T i) (P i) (d i) (h₀ i) (M i) (w i-g i) (effort J Q e i)

theorem transfer (U : ∀ σ : K₀ →+* ℂ, Region C σ) (l : Prime.Limits J I K s r d h₀ p H Q M g)
    (fr : ∀ i, Framework (P i) (X i) (w i)) (size : ∀ i, fro (X i) ≤ (2:ℝ)^|bits (I i)|)
    (coeff : Poly J f) (data : ∀ᶠ i in atTop, Conditions (T i) (X i) r (p i) (H i) (Q i) (f i)) :
    ¬ ArbitrarilyAccurate J U T P d h₀ M w g Q := by
  intro app
  let V (i) := (T i).instance ⌊p i⌋₊ (P i) (X i) (w i)
  have valid : ∀ᶠ i in atTop, Admissible (V i) r (p i) (H i) (Q i) (f i) := by
    filter_upwards [data,l.prec.dominates (Poly.const J 0)] with i hi hp
    exact hi.admissible hp (fr i) (size i)
  apply Chart.transfer (atlas C U) l coeff valid
  intro C₀
  obtain ⟨e,he,a⟩ := app C₀
  exact ⟨e,he,(data.and a).mono fun _ hi => hi.1.recover hi.2⟩

/-- Plane version of Theorem 16.7. -/
theorem plane (U : ∀ σ : K₀ →+* ℂ, Region C σ) {B : ℕ → Bundle Plane}
    {T : ∀ i, Model C (B i).Index (K i) (s i)} {z : ℕ → Finset Plane}
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (on : ∀ i, (B i).On (z i)) (width : ∀ i, W (z i) ≤ 3)
    (coeff : Poly J f)
    (data : ∀ᶠ i in atTop, Conditions (T i) ((B i).Y ℂ) r (p i) (H i) (Q i) (f i)) :
    ¬ ArbitrarilyAccurate J U T (fun i => Laurent.Bound (B i).layout)
      d h₀ M (fun i => (B i).charge W) g Q :=
  transfer U l (fun i => Framework.plane _ (on i) (width i))
    (fun i => Arch.target_size (B i)) coeff data

/-- One-flattening version, Corollary 16.8. -/
theorem cut (U : ∀ σ : K₀ →+* ℂ, Region C σ) {S : ℕ → Type} {B : ∀ i, Bundle (S i)}
    {T : ∀ i, Model C (B i).Index (K i) (s i)} (cut : ∀ i, S i → Bool)
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (coeff : Poly J f)
    (data : ∀ᶠ i in atTop, Conditions (T i) ((B i).Y ℂ) r (p i) (H i) (Q i) (f i)) :
    ¬ ArbitrarilyAccurate J U T (fun i => CutLaw.bound (B i).layout (cut i))
      d h₀ M (fun i => CutLaw.charge (B i) (cut i)) g Q :=
  transfer U l (fun i => Framework.cut (B i) (cut i))
    (fun i => Arch.target_size (B i)) coeff data

/-- Finite-prime transfer on a line, Corollary 16.9. -/
theorem line (U : ∀ σ : K₀ →+* ℂ, Region C σ) {B : ℕ → Bundle ℝ}
    {T : ∀ i, Model C (B i).Index (K i) (s i)} {z : ℕ → Finset ℝ}
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (on : ∀ i, (B i).On (z i)) (width : ∀ i, W (z i) ≤ 3)
    (coeff : Poly J f)
    (data : ∀ᶠ i in atTop, Conditions (T i) ((B i).Y ℂ) r (p i) (H i) (Q i) (f i)) :
    ¬ ArbitrarilyAccurate J U T (fun i => Euclidean.bound (B i).layout)
      d h₀ M (fun i => (B i).charge W) g Q :=
  transfer U l (fun i => Framework.line _ (on i) (width i))
    (fun i => Arch.target_size (B i)) coeff data

end MonicChart
end AtgCheck.Transfer.Chart
