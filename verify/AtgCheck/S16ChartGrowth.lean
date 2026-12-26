import AtgCheck.S16ChartInstance

/-! Polynomial bounds for every fixed power. The overhead in
the number of terms is fixed before choosing the exponent B. -/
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


theorem log_poly (growth : Envelope J none Q) (large : Super J Q) (W : ℕ) :
    Poly J (fun i => logarithm (J.n i) (Q i) W) := by
  obtain ⟨u,p,h⟩ := growth.add (Envelope.const J none 1)
  have e : Poly J (fun i => Real.logb 2 (Q i+1)) := by
    apply p.le
    filter_upwards [h,large.dominates (Poly.const J 0)] with i hi hp
    rw [abs_of_nonneg (by linarith : 0 ≤ Q i + 1),amplifier,mul_one] at hi
    exact ⟨Real.logb_nonneg (by norm_num) (by linarith),
      (Real.logb_le_iff_le_rpow (by norm_num) (by linarith : 0 < Q i+1)).mpr hi⟩
  exact (((Poly.const J 2).add (Poly.scale J)).add e).add (Poly.const J (Real.logb 2 (W+1)))

theorem overhead_poly (rank : Poly J (fun i => Real.logb 2 (finrank ℚ (K i))))
    (log : Poly J u) (n b : ℕ) : Poly J (fun i => overhead (K i) n b (u i)) :=
  ((Poly.const J 2).mul rank).add ((Poly.const J 2).mul
    (((Poly.const J n).mul log).add (Poly.const J (Real.logb 2 (b+1)))))

theorem cost_poly (power : Poly J (fun i => (t i:ℝ))) (coeff : Poly J f) (log : Poly J u)
    (R : ℝ) (W : ℕ) : Poly J (fun i => cost (t i) W (f i) R (u i)) := by
  have a := (Poly.const J 1)
  have b := (Poly.const J 2)
  have e := Poly.const J R
  exact (((b.add (power.mul coeff)).add (power.mul e)).add ((a.add coeff).add (b.mul e))).add
    (((e.mul ((power.mul (Poly.const J W)).add a)).mul log).add e |>.add (e.mul power))

theorem sizes (large : Super J Q) (degree : ∀ᶠ i in atTop, (D i:ℝ) ≤ Q i)
    (coeff : ∀ᶠ i in atTop, 0 ≤ f i) (W B : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ i in atTop, Bounds (D i) (J i^B) W (Q i) (f i) R (logarithm (J.n i) (Q i) W) := by
  have power := (Super.exp J).dominates ((powers J B).add (Poly.const J 1))
  filter_upwards [power,degree,large.dominates (Poly.const J 1),coeff] with i hi hd hq hf
  exact ⟨hd,hq,hf,hr,log_bound (by simpa [Scale.n] using hi) hd hq⟩

lemma nonempty_places (pos : PositiveGap J (fun i => Multiplier.gain (s i))) :
    ∀ᶠ i in atTop, (s i).Nonempty := by
  filter_upwards [pos.positive] with i hi
  by_contra! h
  simp [h,Multiplier.gain] at hi

end AtgCheck.Transfer.Chart
