import AtgCheck.S16ChartCount

/-! Data for the fixed chart in Theorem 16.7. The proof only uses
the identities at the given local points, so they need not arise from
a common generic point. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor Growth
variable [NumberField K] [NumberField K₀] [Fintype I] [NeZero h]
  {C : Rules K₀ n m b h W} {τ : K₀ →+* K} {f : Family I K m D}
  {R F₀ L Q : ℝ}

open TensorRate.Copy

structure Atlas (C : Rules K₀ n m b h W) where
  sheets : ∀ σ : K₀ →+* ℂ, Sheets C σ
  uniform : ∃ R, ∀ σ, Control (sheets σ) R

variable (U : Atlas C)

omit [NumberField K₀] [NeZero h] in
lemma Control.enlarge {σ : K₀ →+* ℂ} {p : Sheets C σ} (h : Control p R) (le : R ≤ L) :
    Control p L := by
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le
  exact ⟨h.nonneg.trans le,h.base.trans le,fun _ _ _ _ => (h.coord _ _ _ _).trans e,
    fun _ _ _ => (h.den _ _ _).trans e,fun _ _ _ _ => (h.inverse _ _ _ _).trans e⟩

omit [NeZero h] in
theorem constant (U : Atlas C) : ∃ R, 0 ≤ R ∧ fee C ≤ R ∧ volume m ≤ R ∧
    ∀ σ, Control (U.sheets σ) R := by
  obtain ⟨R,e⟩ := U.uniform
  exact ⟨max (max (fee C) (volume m)) R,
    (volume_nonneg m).trans ((le_max_right ..).trans (le_max_left ..)),
    (le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
    fun σ => (e σ).enlarge (le_max_right ..)⟩

structure Instance (C : Rules K₀ n m b h W) (I K : Type) [Field K] [NumberField K]
    (s : Finset (FinPlace K)) (D : ℕ) where
  price : Bound I
  X : I → ℂ
  w : ℝ
  x : I → K
  τ : K₀ →+* K
  special : Trace.Emb K
  point : ∀ v : s, Point C ((Prime.atv v.val).comp τ)
  family : s → Family I K m D

variable {s : Finset (FinPlace K)} {r d h₀ q : ℕ} {p H M g D₀ : ℝ}

def Instance.value (T : Instance C I K s D) (v : s) :=
  evaluate (Prime.atv v.val) (T.point v).x (T.family v)

structure Admissible (T : Instance C I K s D) (r : ℕ) (p H Q F₀ : ℝ) : Prop where
  framework : Framework T.price T.X T.w
  target : fro T.X ≤ (2:ℝ)^|bits I|
  arithmetic : Prime.Input s r p H Q T.X T.x T.special T.value
  degree : (D:ℝ) ≤ p
  height : ∀ v, Height.size (T.family v) ≤ Q*F₀

def Available (T : Instance C I K s D) (d h₀ : ℕ) (M g D₀ : ℝ) :=
  ∀ v : s, ∀ σ : Trace.Emb K, Good (U.sheets (σ.comp T.τ)) (T.family v)
    T.price d h₀ M (T.w-g) D₀

theorem expanded {T : Instance C I K s D} (a : Admissible T r p H Q F₀)
    (app : Available U T d h₀ M g D₀)
    (sheets : ∀ σ, Control (U.sheets σ) R) (steps : fee C ≤ R) (letters : volume m ≤ R)
    (bound : Bounds D t W Q F₀ R L) (disc : threshold K ≤ Q) (precision : (q:ℝ) ≤ Q)
    (size : bits I ≤ Q) :
    Prime.Expanded I K s r t q (slots s n b (t*D*W)) d h₀ p H Q M g
      (Q*cost t W F₀ R L) D₀ := by
  let N := Columns n b (t*D*W)
  let c := fun v => coefficients C T.τ (T.family v) t
  refine ⟨T.price,T.w,T.X,T.x,T.special,T.value,a.framework,a.target,a.arithmetic,N,N,
    inferInstance,inferInstance,inferInstance,inferInstance,rfl,c,?_,?_,?_⟩
  · exact fun v => bound.lifts (a.height v) steps disc precision
  · intro v
    exact ⟨_,reduce C T.τ (T.family v) t _ (T.point v)⟩
  exact fun v σ => recovery (sheets (σ.comp T.τ)) (app v σ)
    bound.interpolation (bound.values (a.height v) size letters)

end AtgCheck.Transfer.Chart
