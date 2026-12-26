import AtgCheck.S16ArchGrowth

/-! Theorem 16.4. An eventual obstruction along arbitrary scales.
The number field, the format, the selection of places, the certificates
and all their parameters may change along the sequence. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t d h : ℕ → ℕ} {p H Q M : ℕ → ℝ}

variable {D E : ℕ}

theorem amplifier_le (J : Scale) (e : D ≤ E) :
    ∀ᶠ i in atTop, amplifier J (some D) i ≤ amplifier J (some E) i := by
  filter_upwards [J.large 1] with i hi
  have h : 1 ≤ J i := by unfold Scale.n at hi; exact_mod_cast hi
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (pow_le_pow_right₀ h e)

theorem Envelope.up (e : D ≤ E) (h : Envelope J (some D) M) : Envelope J (some E) M := by
  obtain ⟨u,p,q⟩ := h
  refine ⟨_,p.abs,?_⟩
  filter_upwards [q,amplifier_le J e] with i hi hj
  exact hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul (le_abs_self _) hj (zero_le_one.trans (one_amp ..)) (abs_nonneg _)))

theorem archimedean (size : Poly J (fun i => bits (I i)))
    (rank : Poly J (fun i => Real.logb 2 (finrank ℚ (K i))))
    (disc : Poly J (fun i => threshold (K i)))
    (prec : Super J p) (height : ∀ᶠ i in atTop, p i ≤ H i)
    (lower : PositiveGap J g) (small : Tendsto g atTop (𝓝 0))
    (selected : Envelope J none Q)
    (degree : Poly J (fun i => (d i:ℝ))) (mass : Envelope J none (fun i => (h i:ℝ)))
    (params : Envelope J (some D) M) (pos : ∀ᶠ i in atTop, 0 ≤ M i) :
    ∀ᶠ i in atTop, ∀ (s : Finset (InfinitePlace (K i))) (w : ℝ),
      ¬ Arch.Witness (I i) s (d i) (h i) (precision (p i)) (M i) w (p i) (H i) (Q i) (g i) := by
  classical
  obtain ⟨E,growth⟩ := uniform selected
  have poly := small_poly lower small
  obtain ⟨B,_,obstruct⟩ := obstruction I size prec lower poly rank (max D E)
  let t (i) := J i^B
  let r (i) := precision (p i)
  let N (i) := Arch.magnitude (M i) (g i) (t i) (Q i)
  let err (i) := (Arch.loss (K i) (r i))^2
  let test (i : ℕ) (s : Finset (InfinitePlace (K i))) :=
    ∃ w, Arch.Witness (I i) s (d i) (h i) (r i) (M i) w (p i) (H i) (Q i) (g i)
  let S (i) := Classical.epsilon (test i)
  let m (i) := Arch.count (S i) (g i) (t i)
  have poly_t : Poly J (fun i => (t i:ℝ)) := powers J B
  have n : Envelope J (some (max D E)) N :=
    scalar_bound _ poly poly_t (params.up (le_max_left ..))
      ((growth.and (amplifier_le J (le_max_right D E))).mono fun _ hi => hi.1.trans hi.2)
  have np : ∀ᶠ i in atTop, 0 ≤ N i :=
    pos.mono (fun _ hi => add_nonneg hi (by positivity))
  have count : ∀ᶠ i in atTop, Real.logb 2 (m i) ≤ J.n i^B*g i/100 +
      Real.logb 2 (finrank ℚ (K i)) := by
    filter_upwards [lower.positive,small.eventually_le_const zero_lt_one,Power.penalty_small small]
      with i hi hj hk
    simpa only [Scale.n,t,Nat.cast_pow] using count_words (S i) (t i) hi hj hk
  have dead := obstruct B le_rfl m d h N err degree mass n np (loss prec rank).square count
  have cost := poly_t.add ((size.abs.add (Poly.const J 1)).mul poly_t)
  filter_upwards [dead,plain_bits prec cost,J.large 1,lower.positive,
    small.eventually_le_const (by norm_num : (0:ℝ) < 1/8),height,prec.dominates (Poly.const J 2),
    prec.dominates disc,prec.dominates (size.add (Poly.const J 2)),pos]
    with i stop bits hi hg hs hh hp hk hw hm
  intro s w ok
  obtain ⟨w',candidate⟩ : test i (S i) :=
    Classical.epsilon_spec (show ∃ s, test i s from ⟨s,w,ok⟩)
  have ht : 1 ≤ t i := one_le_pow₀ (by unfold Scale.n at hi; exact_mod_cast hi)
  exact stop (Arch.finite candidate hg hs ht hh hp bits.1 (hk.trans hh) (hw.trans hh) hm bits.2)

end AtgCheck.Transfer.Growth
