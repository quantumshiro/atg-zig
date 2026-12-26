import AtgCheck.S16Grid
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Heavy fibers by Fubini. All ambient measures in this file are
probability measures. Empty tails and atomic marginals are allowed. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}
open MeasureTheory
open scoped ENNReal


variable {a : ℝ}

theorem nonempty {X : Type} [MeasurableSpace X] {μ : Measure X} {E : Set X}
    (h : 0 < μ.real E) : E.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  simp at h

def thick {X Y : Type} [MeasurableSpace X] (μ : Measure X) (E : Set (X×Y)) (a : ℝ) :=
  { y : Y | ENNReal.ofReal (a/2) ≤ μ ((fun x => (x,y)) ⁻¹' E) }

theorem thick_base {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (X×Y)} (hm : MeasurableSet E) (ha : 0 < a) (h : a ≤ (μ.prod ν).real E) :
    MeasurableSet (thick μ E a) ∧ a/2 ≤ ν.real (thick μ E a) := by
  have meas : MeasurableSet (thick μ E a) :=
    measurableSet_le measurable_const (measurable_measure_prodMk_right hm)
  refine ⟨meas,?_⟩
  have bound : (μ.prod ν) E ≤ ν (thick μ E a) + ENNReal.ofReal (a/2) := by
    rw [Measure.prod_apply_symm hm]
    apply le_trans (b:=∫⁻ y, (thick μ E a).indicator (fun _ => (1:ℝ≥0∞)) y +
        ENNReal.ofReal (a/2) ∂ν)
    · apply lintegral_mono
      intro y
      dsimp only
      by_cases e : y ∈ thick μ E a
      · rw [Set.indicator_of_mem e]
        exact prob_le_one.trans (le_add_right le_rfl)
      rw [Set.indicator_of_notMem e,zero_add]
      exact le_of_not_ge e
    rw [lintegral_add_right _ measurable_const,lintegral_indicator meas,lintegral_const,
      lintegral_const,Measure.restrict_apply_univ,one_mul,measure_univ,mul_one]
  have real := ENNReal.toReal_mono (by finiteness) bound
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_ofReal (by positivity)] at real
  rw [measureReal_def] at h ⊢
  linarith

def fiber (E : Set (Domain (n+1))) (b : Domain n) : Set ℂ :=
  {x | Fin.cons x b ∈ E}

theorem fibers (μ : Fin (n+1) → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (Domain (n+1))} (hm : MeasurableSet E) (ha : 0 < a)
    (h : a ≤ (Measure.pi μ).real E) :
    ∃ B : Set (Domain n), MeasurableSet B ∧
      a/2 ≤ (Measure.pi (fun i : Fin n => μ i.succ)).real B ∧
      ∀ b ∈ B, a/2 ≤ (μ 0).real (fiber E b) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
  let F := e.symm ⁻¹' E
  let ν := Measure.pi (fun i : Fin n => μ i.succ)
  have mp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod ν) := by
    simpa [e,ν] using measurePreserving_piFinSuccAbove μ 0
  have b : a ≤ ((μ 0).prod ν).real F := by
    unfold F
    rw [measureReal_def,mp.symm.measure_preimage hm.nullMeasurableSet]
    exact h
  obtain ⟨meas,hb⟩ := thick_base (μ 0) ν (e.symm.measurable hm) ha b
  refine ⟨thick (μ 0) F a,meas,hb,?_⟩
  intro y hy
  have eq : (fun x => (x,y)) ⁻¹' F = fiber E y := by
    ext z
    simp [F,e,fiber]
    rfl
  change ENNReal.ofReal (a/2) ≤ (μ 0) _ at hy
  rw [eq] at hy
  simpa [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ a/2)] using
    ENNReal.toReal_mono (measure_ne_top _ _) hy

end AtgCheck.Transfer.Interpolation
