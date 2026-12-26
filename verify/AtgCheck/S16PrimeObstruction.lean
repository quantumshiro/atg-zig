import AtgCheck.S16Accuracy

/-! An asymptotic form of finite-place transfer for any expansion
with controlled coefficient height, length and interpolation cost. -/
noncomputable section
namespace AtgCheck.Transfer.Prime
open Growth Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t d h : ℕ → ℕ} {p H Q M : ℕ → ℝ}

open Growth Arith
variable {s : ∀ i, Finset (FinPlace (K i))} {r B : ℕ}


structure Limits (J : Scale) (I K : ℕ → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (s : ∀ i, Finset (FinPlace (K i))) (r : ℕ) (d h : ℕ → ℕ) (p H Q M g : ℕ → ℝ) : Prop
    extends Arch.Limits J I K d h p H Q M g where
  ratio : Poly J (fun i => H i/p i)
  rate : Super J (fun i => Q i/p i)
  prime : r.Prime
  over : ∀ᶠ i in atTop, ∀ v ∈ s i, v.resPrime.val = r
  places : PositiveGap J (fun i => Multiplier.gain (s i))

def Expanded (I K : Type) [Fintype I] [Field K] [NumberField K] (s : Finset (FinPlace K))
    (r t q m d h : ℕ) (p H Q M g A D : ℝ) :=
  ∃ (P : Bound I) (w : ℝ) (X : I → ℂ) (x : I → K) (τ : Trace.Emb K)
    (V : ∀ v : s, I → Local v.val),
    Framework P X w ∧ TensorRate.Copy.fro X ≤ (2:ℝ)^|bits I| ∧ Input s r p H Q X x τ V ∧
    ∃ (L N : Type) (_ : Fintype L) (_ : Fintype N) (_ : Nonempty L) (_ : Nonempty N),
      Fintype.card (Terms s L N) = m ∧
      ∃ c : s → L × Entries I t → K,
        (∀ v, threshold K + q + Height.debt (c v) ≤ A) ∧
        (∀ v : s, ∃ z : L → Local v.val,
          ∀ i, word t (V v) i = combine (atv v.val ∘ c v) z i) ∧
        ∀ v σ, Recovery N P d h M (w-g) D A (c v) σ

def CanExpand (J : Scale) (I K : ℕ → Type) [∀ i, Fintype (I i)]
    [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (s : ∀ i, Finset (FinPlace (K i))) (r : ℕ) (d h : ℕ → ℕ)
    (p H Q M g u : ℕ → ℝ) (B : ℕ) :=
  ∃ (m : ℕ → ℕ) (f : ℕ → ℝ), Poly J f ∧ (∀ᶠ i in atTop, 0 ≤ f i) ∧
    (∀ᶠ i in atTop, Real.logb 2 (m i) ≤ u i) ∧
    ∀ C₀ : ℕ, ∃ C ≥ C₀, ∀ᶠ i in atTop,
      Expanded (I i) (K i) (s i) r (J i ^ B) (precision (p i)) (m i) (d i) (h i)
        (p i) (H i) (Q i) (M i) (g i) (Q i * f i) (effort J Q C i)

theorem obstruction (l : Limits J I K s r d h p H Q M g) (overhead : Poly J u) :
    ¬ ∀ B : ℕ, 0 < B → CanExpand J I K s r d h p H Q M g u B := by
  obtain ⟨D,params⟩ := l.params
  obtain ⟨E,growth⟩ := uniform l.selected
  have poly := small_poly l.lower l.small
  have large := high l.prec l.rate
  have ratio := faster l.prec l.height l.ratio l.rate
  intro chart
  apply modular I l.size l.prec l.lower poly overhead (max D E)
  intro B hb
  obtain ⟨m,a,cost,pos,count,app⟩ := chart B hb
  let t (i) := J i^B
  let q (i) := precision (p i)
  let A (i) := Q i*a i
  let N (i) := magnitude (M i) (2*A i)
  have power : Poly J (fun i => (t i:ℝ)) := Growth.powers J B
  obtain ⟨C₀,hc⟩ := accuracy cost large power
  obtain ⟨C,hC,info⟩ := app C₀
  let rem (i) := (Arch.loss (K i) (q i) + error (t i) (m i) (A i) (2*A i) (effort J Q C i))^2
  have n : Envelope J (some (max D E)) N :=
    Growth.magnitude cost (params.up (le_max_left ..))
      ((growth.and (amplifier_le J (le_max_right D E))).mono fun _ hi => hi.1.trans hi.2)
  have np : ∀ᶠ i in atTop, 0 ≤ N i :=
    l.pos.mono (fun _ hi => add_nonneg hi (by positivity))
  obtain ⟨small,words⟩ := extra power poly l.lower overhead count
  have tiny : Tiny J rem := ((loss l.prec l.rank).add (accurate large words (hc C hC))).square
  refine ⟨m,d,h,N,rem,l.degree,l.mass,n,np,tiny,by simpa [Scale.n,t] using small,?_⟩
  have budget := prime_budget l.size l.disc l.prec l.height ratio l.prime l.over l.places B
  filter_upwards [info,budget,l.places.positive,l.lower.positive,l.pos,pos] with i e b live hg hm ha
  obtain ⟨P,w,X,x,τ,V,F,size,input,L,R,fl,fr,nl,nr,eq,c,he,rel,recov⟩ := e
  have ne : (s i).Nonempty := by
    by_contra! h
    simp [Multiplier.gain,h] at live
  unfold rem
  rw [←eq]
  have ea : 0 ≤ A i := mul_nonneg b.hQ ha
  have ed : 0 ≤ effort J Q C i := mul_nonneg b.hQ (pow_nonneg (Nat.cast_nonneg _) _)
  exact finite F size input b he rel ne ea ed hm hg.le recov

end AtgCheck.Transfer.Prime
