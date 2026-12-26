import AtgCheck.S16ChartGrowth

/-! Theorem 16.7 on any fixed chart in the power basis. The subset
of useful specializations may vary with the embedding, the finite
place, the accuracy request and the index of the sequence. -/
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

variable {n m b h W : ℕ}

variable {K₀ : Type} [Field K₀] [NumberField K₀] [NeZero h] {C : Rules K₀ n m b h W}
  {T : ∀ i, Instance C (I i) (K i) (s i) (D i)}


def Arbitrary (U : Atlas C) (J : Scale) (T : ∀ i, Instance C (I i) (K i) (s i) (D i))
    (d h₀ : ℕ → ℕ) (M g Q : ℕ → ℝ) :=
  ∀ C₀ : ℕ, ∃ e ≥ C₀, ∀ᶠ i in atTop,
    Available U (T i) (d i) (h₀ i) (M i) (g i) (effort J Q e i)

theorem transfer (U : Atlas C) (l : Prime.Limits J I K s r d h₀ p H Q M g)
    (coeff : Poly J f)
    (a : ∀ᶠ i in atTop, Admissible (T i) r (p i) (H i) (Q i) (f i)) :
    ¬ Arbitrary U J T d h₀ M g Q := by
  intro app
  obtain ⟨R,hr,hc,hm,sheets⟩ := constant U
  have highQ := high l.prec l.rate
  have log := log_poly l.selected highQ W
  have extra := overhead_poly l.rank log n b
  apply Prime.obstruction l extra
  have live := nonempty_places l.places
  have fpos : ∀ᶠ i in atTop, 0 ≤ f i := by
    filter_upwards [live,a,highQ.dominates (Poly.const J 1)] with i hi data big
    obtain ⟨v,hv⟩ := hi
    have e := ((Height.debt_nonneg _).trans (Height.debt_le _)).trans (data.height ⟨v,hv⟩)
    exact nonneg_of_mul_nonneg_right e (zero_lt_one.trans_le big)
  have below : ∀ᶠ i in atTop, p i ≤ Q i := by
    filter_upwards [l.prec.dominates (Poly.const J 1),l.rate.dominates (Poly.const J 1)]
      with i hi hq
    exact (one_le_div (zero_lt_one.trans_le hi)).mp hq
  have degree := (a.and below).mono fun i hi => hi.1.degree.trans hi.2
  intro B _
  have allowed := sizes highQ degree fpos W B hr
  let m' (i) := slots (s i) n b (J i^B*D i*W)
  refine ⟨m',_,cost_poly (powers J B) coeff log R W,allowed.mono fun i h => h.nonneg,?_,?_⟩
  · filter_upwards [allowed,live,l.over] with i bounds ok above
    exact slot_bound l.prime above ok bounds.logarithm
  intro C₀
  obtain ⟨e,he,work⟩ := app C₀
  refine ⟨e,he,?_⟩
  filter_upwards [work,a,allowed,highQ.dominates l.disc,highQ.dominates l.size,
    plain_bits l.prec (Poly.const J 0),below] with i hi data bounds disc size prec hp
  exact expanded U data hi sheets hc hm bounds disc (prec.1.trans hp) size

end AtgCheck.Transfer.Chart
