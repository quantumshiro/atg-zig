import AtgCheck.S16PlaneLower
import AtgCheck.S16CutLower

/-! The common obstruction in the plane, on a line and for a single
flattening. The latter uses only the robust rank lower bound. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
variable {I J S : Type} [Fintype I] [Fintype J] [Nonempty J]
    {t q b d h s : ℕ} {M w g ε C : ℝ}

def ideal (X : I → ℂ) (t : ℕ) : Entries I t → ℂ := tensor (fun _ => X)

structure Budget (I : Type) (t q b : ℕ) (E : ℝ) : Prop where
  precision : 2 ≤ q
  denominator : b ≤ q
  error : E ≤ 1/4
  relative : fraction E b q ≤ 1/2
  format : 3*fraction E b q*(t*bits I) ≤ 1

/-- Each tensor price comes with its own price on tensor powers. -/
structure Framework (P : Bound I) (X : I → ℂ) (w : ℝ) : Prop where
  grid (t : ℕ) (i : Entries I t) : Robust.DivBy (ideal X t i) 0
  result (t : ℕ) : ∃ Q : Bound (Entries I t), Laws Q ∧ Powers P Q ∧
    ∀ q b E, Budget I t q b E → Lower Q (ideal X t) q b E (t*w-14)

namespace Framework

theorem euclidean {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    (B : Bundle F) {R : Finset F} (on : B.On R) (hw : W R ≤ 3) :
    Framework (Euclidean.bound B.layout) (B.Y ℂ) (B.charge W) where
  grid := Target.real B
  result t := by
    refine ⟨Euclidean.bound (B.layout.pow t), Euclidean.laws
      ((B.layout.supp_pow t).trans (Bundle.On.supp on)) hw, Euclidean.powers t,?_⟩
    intro q b E budget
    exact Euclidean.lower B on hw (by have := budget.precision;omega) budget.relative budget.format

theorem plane (B : Bundle Plane) {R : Finset Plane} (on : B.On R) (hw : W R ≤ 3) :
    Framework (Laurent.Bound B.layout) (B.Y ℂ) (B.charge W) := euclidean B on hw

theorem line (B : Bundle ℝ) {R : Finset ℝ} (on : B.On R) (hw : W R ≤ 3) :
    Framework (Euclidean.bound B.layout) (B.Y ℂ) (B.charge W) where
  grid := Target.real B
  result t := by
    refine ⟨Euclidean.bound (B.layout.pow t), Euclidean.laws
      ((B.layout.supp_pow t).trans (Bundle.On.supp on)) hw, Euclidean.powers t,?_⟩
    intro q b E budget
    exact LineLaw.lower B on hw (by have := budget.precision;omega) budget.relative budget.format

theorem cut (B : Bundle S) (f : S → Bool) :
    Framework (CutLaw.bound B.layout f) (B.Y ℂ) (CutLaw.charge B f) where
  grid := Target.real B
  result t := by
    refine ⟨_, CutLaw.laws _ f, CutLaw.powers B.layout f t,?_⟩
    intro q b E budget Z L G u eq hz hg he cost
    exact le_trans (by linarith : (t:ℝ)*CutLaw.charge B f-14 ≤ t*CutLaw.charge B f-3)
      (CutLaw.lower B f budget.precision budget.denominator budget.error Z L G u eq hz hg he cost)

/-- A finite forbidden decomposition. The real constants in the
hypotheses are the ones used to choose the power in Lemma 16.2. -/
theorem forbidden {P : Bound I} {X : I → ℂ} (F : Framework P X w)
    (p : Products J P t d h M (t*(w-g/2)))
    (G L : Entries I t → ℂ) (eq : ideal X t = p.value+G+L)
    (hg : ∀ i, Robust.DivBy (G i) q) (hl : square L ≤ ε)
    (hp : 0 ≤ M) (hm : M ≤ 2^s)
    (budget : Budget I t q b
      (Products.errorSq (Fintype.card I ^ t) (Fintype.card J) t d h s b M ε))
    (count : Real.logb 2 (Fintype.card J) ≤ t*g/100+C)
    (gap : 3*C+3*Real.logb 2 (4*((Products.degree t d*s:ℕ):ℝ)+2)+14 < 47*t*g/100) :
    False := by
  obtain ⟨Q,laws,powers,lower⟩ := F.result t
  have shape : Fintype.card (Entries I t) = Fintype.card I ^ t := by simp [Entries]
  rw [← shape] at budget
  have price := p.modular hp hm laws powers _ G L eq (F.grid t) hg hl (lower _ _ _ budget)
  exact Products.contradiction price count gap

end Framework
end AtgCheck.Transfer
