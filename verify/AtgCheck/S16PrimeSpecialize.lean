import AtgCheck.S16PrimeTransfer

/-! Specializing finite-place transfer to the plane, one chosen
cut and the line. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W₀ D t l : ℕ}

open Tensor Schanuel TensorPrice TensorRate
variable {S : Type} [NumberField K] {C : Rules K₀ n m b h W₀} {s : Finset (FinPlace K)}
  {B : Bundle S}

structure Data (C : Rules K₀ n m b h W₀) (B : Bundle S) (K : Type) [Field K] [NumberField K]
    (s : Finset (FinPlace K)) (D : ℕ) where
  x : B.Index → K
  τ : K₀ →+* K
  special : Trace.Emb K
  point : ∀ v : s, Point C ((Prime.atv v.val).comp τ)
  family : s → Family B.Index K m D

def Data.attach (T : Data C B K s D) (P : Bound B.Index) (w : ℝ) : Instance C B.Index K s D :=
  ⟨P,B.Y ℂ,w,T.x,T.τ,T.special,T.point,T.family⟩

def Data.value (T : Data C B K s D) (v : s) :=
  evaluate (Prime.atv v.val) (T.point v).x (T.family v)

structure Suitable (T : Data C B K s D) (r : ℕ) (p H Q F₀ : ℝ) : Prop where
  arithmetic : Prime.Input s r p H Q (B.Y ℂ) T.x T.special T.value
  degree : (D:ℝ) ≤ p
  height : ∀ v, Height.size (T.family v) ≤ Q*F₀

lemma Suitable.paired {T : Data C B K s D} {r : ℕ} {p H Q F₀ : ℝ}
    {P : Bound B.Index} {w : ℝ}
    (a : Suitable T r p H Q F₀) (price : Framework P (B.Y ℂ) w) :
    Admissible (T.attach P w) r p H Q F₀ :=
  ⟨price,Arch.target_size B,a.arithmetic,a.degree,a.height⟩

open Growth Filter
variable {J : Scale} {K : ℕ → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {D d h₀ : ℕ → ℕ} {g f p H Q M : ℕ → ℝ}
    {s : ∀ i, Finset (FinPlace (K i))} {r : ℕ} [NumberField K₀] [NeZero h]

/-- Theorem 16.7. -/
theorem plane (U : Atlas C) {B : ℕ → Bundle Plane} {z : ℕ → Finset Plane}
    {T : ∀ i, Data C (B i) (K i) (s i) (D i)}
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (coeff : Poly J f) (on : ∀ i, (B i).On (z i)) (width : ∀ i, W (z i) ≤ 3)
    (a : ∀ᶠ i in atTop, Suitable (T i) r (p i) (H i) (Q i) (f i)) :
    ¬ Arbitrary U J (fun i => (T i).attach (Laurent.Bound (B i).layout) ((B i).charge W))
      d h₀ M g Q :=
  transfer U l coeff (a.mono fun i hi => hi.paired (Framework.plane _ (on i) (width i)))

/-- Corollary 16.8. The flattening may vary with the tensor. -/
theorem cut (U : Atlas C) {S : ℕ → Type} {B : ∀ i, Bundle (S i)} (cut : ∀ i, S i → Bool)
    {T : ∀ i, Data C (B i) (K i) (s i) (D i)}
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (coeff : Poly J f) (a : ∀ᶠ i in atTop, Suitable (T i) r (p i) (H i) (Q i) (f i)) :
    ¬ Arbitrary U J (fun i => (T i).attach (CutLaw.bound (B i).layout (cut i))
      (CutLaw.charge (B i) (cut i))) d h₀ M g Q :=
  transfer U l coeff (a.mono fun i hi => hi.paired (Framework.cut _ (cut i)))

/-- Finite-prime half of Corollary 16.9. -/
theorem line (U : Atlas C) {B : ℕ → Bundle ℝ} {z : ℕ → Finset ℝ}
    {T : ∀ i, Data C (B i) (K i) (s i) (D i)}
    (l : Prime.Limits J (fun i => (B i).Index) K s r d h₀ p H Q M g)
    (coeff : Poly J f) (on : ∀ i, (B i).On (z i)) (width : ∀ i, W (z i) ≤ 3)
    (a : ∀ᶠ i in atTop, Suitable (T i) r (p i) (H i) (Q i) (f i)) :
    ¬ Arbitrary U J (fun i => (T i).attach (Euclidean.bound (B i).layout) ((B i).charge W))
      d h₀ M g Q :=
  transfer U l coeff (a.mono fun i hi => hi.paired (Framework.line _ (on i) (width i)))

end AtgCheck.Transfer.Chart
