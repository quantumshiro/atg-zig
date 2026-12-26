import AtgCheck.S16Gap

/-! Lemma 16.2. No decomposition for all fixed powers. The same
precision schedule works along arbitrary unbounded sequences and with
changing formats, auxiliary index types, and numbers of certificates. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical Topology
variable {J : Scale} {m t d h N : ℕ → ℕ} {M P ε : ℕ → ℝ}

variable {g A : ℕ → ℝ}

def Decomposable (I : Type) [Fintype I] (t q m d h : ℕ) (M g ε : ℝ) :=
  ∃ (X : I → ℂ) (price : Bound I) (w : ℝ), Framework price X w ∧
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R), Fintype.card R = m ∧
    ∃ (p : Products R price t d h M (t*(w-g/2))) (G L : Entries I t → ℂ),
      ideal X t = p.value+G+L ∧ (∀ i, Robust.DivBy (G i) q) ∧ square L ≤ ε

/-- The term count excess A and the exponent D in the parameter
bound are fixed before choosing B. All other polynomial bounds may
even depend on B. A includes any fixed multiple of log t, because for
each fixed B that term is eventually bounded by J². -/
theorem obstruction (I : ℕ → Type) [∀ i, Fintype (I i)]
    (size : Poly J (fun i => bits (I i))) (prec : Super J P)
    (positive : PositiveGap J g) (small : Poly J g) (overhead : Poly J A) (D : ℕ) :
    ∃ B₀ : ℕ, 0 < B₀ ∧ ∀ B ≥ B₀,
      ∀ (m d h : ℕ → ℕ) (M ε : ℕ → ℝ),
      Poly J (fun i => (d i:ℝ)) → Envelope J none (fun i => (h i:ℝ)) →
      Envelope J (some D) M → (∀ᶠ i in atTop, 0 ≤ M i) → Tiny J ε →
      (∀ᶠ i in atTop, Real.logb 2 (m i) ≤ (J.n i)^B*g i/100+A i) →
      ∀ᶠ i in atTop, ¬ Decomposable (I i) (J i^B) (precision (P i))
        (m i) (d i) (h i) (M i) (g i) (ε i) := by
  obtain ⟨B₀,h₀,test⟩ := gap positive overhead D
  refine ⟨B₀,h₀,?_⟩
  intro B hB m d h M ε degree mass params pos negligible count
  have power := powers J B
  have terms : ∀ᶠ i in atTop, Real.logb 2 (m i) ≤ ((J i^B:ℕ):ℝ)*g i/100+A i := by
    simpa [Scale.n] using count
  have paid := budget size power prec (error_negligible
    (power_count (entry_count size) power)
    (count_bound power small overhead terms) power degree mass params prec negligible)
  filter_upwards [test B hB d degree,fine_large D params,pos,paid,terms] with i ht hM hp ok c
  rintro ⟨X,price,w,F,R,fin,ne,card,p,G,L,eq,hg,hl⟩
  rw [← card] at c ok
  exact F.forbidden p G L eq hg hl hp hM ok c ht

/-- If a family is asserted to exist for every positive fixed B,
specializing it to one large enough B contradicts the preceding theorem. -/
theorem modular (I : ℕ → Type) [∀ i, Fintype (I i)]
    (size : Poly J (fun i => bits (I i))) (prec : Super J P)
    (positive : PositiveGap J g) (small : Poly J g) (overhead : Poly J A) (D : ℕ) :
    ¬ ∀ B : ℕ, 0 < B →
      ∃ (m d h : ℕ → ℕ) (M ε : ℕ → ℝ),
      Poly J (fun i => (d i:ℝ)) ∧ Envelope J none (fun i => (h i:ℝ)) ∧
      Envelope J (some D) M ∧ (∀ᶠ i in atTop, 0 ≤ M i) ∧ Tiny J ε ∧
      (∀ᶠ i in atTop, Real.logb 2 (m i) ≤ (J.n i)^B*g i/100+A i) ∧
      ∀ᶠ i in atTop, Decomposable (I i) (J i^B) (precision (P i))
        (m i) (d i) (h i) (M i) (g i) (ε i) := by
  intro exist
  obtain ⟨B,hB,limit⟩ := obstruction I size prec positive small overhead D
  obtain ⟨m,d,h,M,ε,degree,mass,params,pos,tiny,count,all⟩ := exist B hB
  obtain ⟨i,live,dead⟩ :=
    (all.and (limit B le_rfl m d h M ε degree mass params pos tiny count)).exists
  exact dead live

end AtgCheck.Transfer.Growth
