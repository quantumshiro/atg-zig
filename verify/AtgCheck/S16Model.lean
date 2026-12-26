import AtgCheck.S16Atlas

/-! Polynomial input in the original affine coordinates. The conversion
to words and reduced monomials is internal to the theorem. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Polynomial
open scoped NNReal
namespace MonicChart

variable {C : MonicChart K₀ n m b} {σ : K →+* ℂ} [NumberField K] {s : Finset (FinPlace K)}

open Tensor TensorRate.Copy


structure Model (C : MonicChart K₀ n m b) (I K : Type) [Field K] [NumberField K]
    (s : Finset (FinPlace K)) where
  τ : K₀ →+* K
  special : Trace.Emb K
  x : I → K
  a : ∀ v : s, Fin n → Local v.val
  z : ∀ v : s, Local v.val
  den : ∀ v, baseMap ((Prime.atv v.val).comp τ) (a v) C.den ≠ 0
  equation : ∀ v, (C.specialized ((Prime.atv v.val).comp τ) (a v)).eval (z v) = 0
  family : s → Polys I K m

def specialize (f : Polys I K m) (τ : K₀ →+* K) (σ : K →+* F) (a : Fin n → F) (z : F)
    (C : MonicChart K₀ n m b) :=
  fun i => MvPolynomial.eval₂ σ (C.coordinates (σ.comp τ) a z) (f i)

def Model.localValue (T : Model C I K s) (v : s) :=
  specialize (T.family v) T.τ (Prime.atv v.val) (T.a v) (T.z v) C

def Model.instance (T : Model C I K s) (D : ℕ) (P : Bound I) (X : I → ℂ) (w : ℝ) :
    Instance C.rules I K s D where
  price := P
  X := X
  w := w
  x := T.x
  τ := T.τ
  special := T.special
  point v := C.point _ _ _ (T.den v) (T.equation v)
  family v := encode (T.family v) D

variable [Fintype I] {P : Bound I} {X : I → ℂ} {T : Model C I K s}
    {p H Q F₀ w M g D₀ : ℝ} {r d h₀ : ℕ}

structure Conditions (T : Model C I K s) (X : I → ℂ) (r : ℕ) (p H Q F₀ : ℝ) : Prop where
  input : Prime.Input s r p H Q X T.x T.special T.localValue
  degree : ∀ v i, ((T.family v i).totalDegree:ℝ) ≤ p
  height : ∀ v, Height.size (entries (T.family v)) ≤ Q*F₀

lemma Conditions.bound (u : Conditions T X r p H Q F₀) (v i) :
    (T.family v i).totalDegree ≤ ⌊p⌋₊ := Nat.le_floor (u.degree v i)

lemma Conditions.admissible (u : Conditions T X r p H Q F₀) (hp : 0 ≤ p)
    (fr : Framework P X w) (size : fro X ≤ (2:ℝ)^|bits I|) :
    Admissible (T.instance ⌊p⌋₊ P X w) r p H Q F₀ := by
  refine ⟨fr,size,?_,Nat.floor_le hp,?_⟩
  · have e : (T.instance ⌊p⌋₊ P X w).value = T.localValue := by
      funext v i
      exact eval_encode _ (u.bound v) _ _ _
    rw [e]; exact u.input
  intro v
  exact (size_encode _ (u.bound v)).le.trans (u.height v)

def Useful (U : ∀ σ : K₀ →+* ℂ, Region C σ) (T : Model C I K s)
    (P : Bound I) (d h₀ : ℕ) (M u D₀ : ℝ) :=
  ∀ (v : s) (σ : Trace.Emb K),
    let e := U (σ.comp T.τ)
    ∃ E : Set (Domain n), MeasurableSet E ∧ (∀ a ∈ E, e.disc.contains a) ∧
      1/2 ≤ e.disc.measure.real E ∧ ∀ a ∈ E, ∀ z : ℂ,
      (C.specialized (σ.comp T.τ) a).eval z = 0 →
      ∃ Y, Certified P d h₀ M Y u ∧
        fro (specialize (T.family v) T.τ σ a z C - Y) ≤ (2:ℝ)^(-D₀)

theorem Conditions.recover [NumberField K₀] {U : ∀ σ : K₀ →+* ℂ, Region C σ}
    (u : Conditions T X r p H Q F₀) (a : Useful U T P d h₀ M (w-g) D₀) :
    Available (atlas C U) (T.instance ⌊p⌋₊ P X w) d h₀ M g D₀ := by
  intro v σ
  obtain ⟨E,meas,inside,mass,work⟩ := a v σ
  refine ⟨E,meas,inside,mass,?_⟩
  intro x hx ha j
  let y := U (σ.comp T.τ)
  let z := y.lift x ha j
  have root : (C.specialized (σ.comp T.τ) x).eval z = 0 :=
    (C.branches _ x (y.regular x ha)).choose_spec.2 j
  obtain ⟨Y,cert,small⟩ := work x hx z root
  have eq : evaluate σ (C.coordinates (σ.comp T.τ) x z) (encode (T.family v) ⌊p⌋₊) =
      specialize (T.family v) T.τ σ x z C := funext (eval_encode _ (u.bound v) _ _)
  rw [←eq] at small
  exact ⟨Y,cert,small⟩

end MonicChart
end AtgCheck.Transfer.Chart
