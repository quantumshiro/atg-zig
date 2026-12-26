import AtgCheck.S16Sampling

/-! A nested family of interpolation nodes with control of each
coefficient multiplier. The induction uses a common separation scale. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}
open MeasureTheory
open scoped ENNReal

variable {a C : ℝ}

theorem hierarchical (μ : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    (hc : 1 ≤ C) (balls : ∀ i, SmallBalls (μ i) C)
    (hd : 0 < δ) (hu : δ ≤ 1)
    (E : Set (Domain n)) (hm : MeasurableSet E)
    (hR : 0 ≤ R) (bound : ∀ x ∈ E, ∀ i, ‖x i‖ ≤ R)
    (h : ((D:ℝ)+1)*(C*δ)*2^n ≤ (Measure.pi μ).real E) :
    ∃ g : Scheme n D, (∀ i, g.point i ∈ E) ∧
      ∀ k i, ‖g.multiplier k i‖ ≤ ((1+R)/δ)^(D*n) := by
  have pos : 0 < C := by linarith
  induction n with
  | zero =>
    obtain ⟨y,hy⟩ := nonempty (lt_of_lt_of_le (by positivity) h)
    refine ⟨single D,fun i => ?_,?_⟩
    · rwa [Subsingleton.elim ((single D).point i) y]
    simp [single]
  | succ n ih =>
    obtain ⟨B,mB,hB,sections⟩ := fibers μ hm (by positivity) h
    have step : ((D:ℝ)+1)*(C*δ)*2^(n+1)/2 = ((D:ℝ)+1)*(C*δ)*2^n := by rw [pow_succ];ring
    rw [step] at hB
    simp_rw [step] at sections
    have cap : ∀ x ∈ B, ∀ i, ‖x i‖ ≤ R := by
      intro x hx i
      obtain ⟨z,hz⟩ := nonempty (lt_of_lt_of_le (by positivity) (sections x hx))
      exact bound (Fin.cons z x) hz i.succ
    obtain ⟨b,hb,xb⟩ := ih (fun i => μ i.succ) (fun i => balls i.succ) B mB cap hB
    have sel (i) := select hc (balls 0) hd hu (D+1) (E:=fiber E (b.point i)) (by
      rw [Nat.cast_add,Nat.cast_one]
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
        (sections _ (hb i)))
    choose x hx sep using sel
    have inj (i) : Function.Injective (x i) := by
      intro j k e
      by_contra neq
      have hb := sep i j k neq
      rw [e,sub_self,norm_zero] at hb
      exact hd.not_ge hb
    refine ⟨combine b x inj, fun i => hx (Fin.tail i) (i 0),?_⟩
    intro k i
    change ‖b.multiplier (Fin.tail k) (Fin.tail i) * weight (x (Fin.tail i)) (k 0) (i 0)‖ ≤ _
    rw [norm_mul,Nat.mul_succ,pow_add]
    refine mul_le_mul (xb _ _) (weight_le _ ?_ hd (sep (Fin.tail i)) _ _) (norm_nonneg _) (by positivity)
    intro j
    exact bound (Fin.cons (x _ j) (b.point (Fin.tail i))) (hx _ j) 0

theorem separated (μ : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    (hc : 1 ≤ C) (balls : ∀ i, SmallBalls (μ i) C)
    (E : Set (Domain n)) (hm : MeasurableSet E)
    (hR : 0 ≤ R) (bound : ∀ x ∈ E, ∀ i, ‖x i‖ ≤ R)
    (ha : 0 < a) (hmass : a ≤ (Measure.pi μ).real E) (D : ℕ) :
    ∃ g : Scheme n D, (∀ i, g.point i ∈ E) ∧
      ∀ k i, ‖g.multiplier k i‖ ≤ ((1+R)*C*2^n*((D:ℝ)+1)/a)^(D*n) := by
  have pos : 0 < C := by linarith
  let δ := a / (((D:ℝ)+1)*C*2^n)
  have hd : 0 < δ := by unfold δ; positivity
  have cap : a ≤ 1 := hmass.trans (by
    simpa [measureReal_def] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞)
      (prob_le_one (μ:=Measure.pi μ) (s:=E)))
  have hu : δ ≤ 1 := div_le_one_of_le₀
    (cap.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) hc) (one_le_pow₀ (by norm_num)))) (by positivity)
  have eq : (1+R)/δ = (1+R)*C*2^n*((D:ℝ)+1)/a := by unfold δ;field_simp
  rw [← eq]
  apply hierarchical μ hc balls hd hu E hm hR bound
  exact (show ((D:ℝ)+1)*(C*δ)*2^n = a by unfold δ;field_simp).le.trans hmass

end AtgCheck.Transfer.Interpolation
