import AtgCheck.S16Separation

/-! A genuine monic chart over a number field has the uniform sheet
bounds needed by the recovery theorem, by compactness and separability. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Polynomial
open scoped NNReal
namespace MonicChart

variable (C : MonicChart K₀ n m b) (σ : K₀ →+* ℂ)


structure Region (C : MonicChart K₀ n m b) (σ : K₀ →+* ℂ) where
  disc : Polydisc n
  denominator : ∀ a, disc.contains a → baseMap σ a C.den ≠ 0
  regular : ∀ a, disc.contains a → (C.specialized σ a).Separable

variable {C σ} (p : Region C σ)

def Region.lift (a : Domain n) (ha : p.disc.contains a) :=
  (C.branches σ a (p.regular a ha)).choose

def Region.sheets : Sheets C.rules σ where
  disc := p.disc
  point a ha k := C.point σ a (p.lift a ha k) (p.denominator a ha)
    ((C.branches σ a (p.regular a ha)).choose_spec.2 k)
  base _ _ _ := rfl
  distinct a ha := (C.branches σ a (p.regular a ha)).choose_spec.1

theorem Region.large : ∃ R, Control p.sheets R := by
  obtain ⟨R,hR,bound⟩ := C.bounded_roots σ p.disc
  obtain ⟨δ,hδ,sep⟩ := C.separation σ p.disc p.regular
  have root (a) (ha : p.disc.contains a) (j) :
      (C.specialized σ a).eval (p.lift a ha j) = 0 :=
    (C.branches σ a (p.regular a ha)).choose_spec.2 j
  have h (a) (ha : p.disc.contains a) (j) : ‖p.lift a ha j‖ ≤ R := bound a ha _ (root a ha j)
  have e (a) (ha : p.disc.contains a) (j k) (ne : j ≠ k) :
      δ ≤ ‖p.lift a ha j - p.lift a ha k‖ := sep a ha _ _ (root a ha j) (root a ha k)
    ((C.branches σ a (p.regular a ha)).choose_spec.1.ne ne)
  let s := {a | p.disc.contains a} ×ˢ Metric.closedBall (0:ℂ) R
  have compact_s : IsCompact s := (compact p.disc).prod (isCompact_closedBall ..)
  have cont (i : Fin m) :
      ContinuousOn (fun z : Domain n × ℂ => C.coordinates σ z.1 z.2 i) s :=
    (continuous_value σ (C.num i)).continuousOn.div
      ((continuous_entry σ C.den).comp continuous_fst).continuousOn
      (fun x hx => p.denominator _ hx.1)
  choose f hf using fun i => compact_s.exists_bound_of_continuousOn (cont i)
  obtain ⟨U,hu⟩ := (Set.finite_range f).exists_le
  obtain ⟨V,hv⟩ := (compact p.disc).exists_bound_of_continuousOn
    (continuous_entry σ C.den).continuousOn
  let A := max (max U V) (((1+R)/δ)^b)
  let L := max (max 0 p.disc.loss) (Real.logb 2 (max 1 A))
  have top : A ≤ (2:ℝ)^L :=
    (le_max_right _ _).trans
      ((Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le (le_max_left 1 A))).mp
        (le_max_right _ _))
  refine ⟨L,((le_max_left ..).trans (le_max_left ..)),((le_max_right ..).trans (le_max_left ..)),
    ?_,?_,?_⟩
  · intro a ha j i
    have hs : (a,p.lift a ha j) ∈ s := ⟨ha,by simpa using h a ha j⟩
    exact (hf i _ hs).trans ((hu _ ⟨i,rfl⟩).trans ((le_max_left _ V).trans
      ((le_max_left ..).trans top)))
  · exact fun a ha j => (hv a ha).trans ((le_max_right U _).trans ((le_max_left ..).trans top))
  exact fun a ha j k => (weight_le (p.lift a ha) (h a ha) hδ (e a ha) j k).trans
    ((le_max_right ..).trans top)

variable [NumberField K₀]

def atlas (C : MonicChart K₀ n m b) (p : ∀ σ : K₀ →+* ℂ, Region C σ) : Atlas C.rules where
  sheets σ := (p σ).sheets
  uniform := by
    choose f h using fun σ => (p σ).large
    obtain ⟨R,hR⟩ := (Set.finite_range f).exists_le
    exact ⟨R,fun σ => (h σ).enlarge (hR _ ⟨σ,rfl⟩)⟩

end MonicChart
end AtgCheck.Transfer.Chart
