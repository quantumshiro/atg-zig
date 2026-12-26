import AtgCheck.S16Coordinates

/-! A path expansion for a powered polynomial family. Its length
before collecting like monomials is irrelevant to the final count. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}


def concat (w : Fin t → Pattern m D) : Pattern m (t*D) :=
  fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem concatenate (x : Fin m → F) (w : Fin t → Pattern m D) :
    (∏ i, monomial x (w i)) = monomial x (concat w) := by
  unfold monomial
  rw [←Equiv.prod_comp finProdFinEquiv (fun i => letter x (concat w i)), Fintype.prod_prod_type]
  simp [concat]

abbrev Paths (m D t h : ℕ) := (Fin t → Pattern m D) × (Fin (t*D) → Fin h)
abbrev Columns (n b H : ℕ) := Grid n H × Nodes b

variable (C : Rules K₀ n m b h W) (τ : K₀ →+* K)

def endpoint (r : Paths m D t h) := walk C (t*D) (concat r.1) r.2 0

def column (r : Paths m D t h) : Columns n b (t*D*W) :=
  (fun i => ⟨(endpoint C r).exp i,Nat.lt_succ_of_le (degree C _ _ _ _)⟩, (endpoint C r).next)

def raw (f : Family I K m D) (r : Paths m D t h) (i : Entries I t) :=
  (∏ k, f (i k,r.1 k))*τ (endpoint C r).coeff

def basis {H : ℕ} (a : Fin n → F) (z : F) (j : Columns n b H) :=
  (∏ k, a k ^ (j.1 k).val) * z ^ j.2.val

def coefficients (f : Family I K m D) (t : ℕ) :
    Columns n b (t*D*W) × Entries I t → K :=
  fun z => ∑ r, if z.1 = column C r then raw C τ f r z.2 else 0

theorem collect (f : Family I K m D) (t : ℕ) (σ : K →+* F) (a : Fin n → F) (z : F)
    (i : Entries I t) :
    Prime.combine (σ ∘ coefficients C τ f t) (basis a z) i =
      ∑ r, σ (raw C τ f r i) * basis a z (column C r) := by
  simp only [Prime.combine,coefficients,Function.comp_apply,map_sum,apply_ite σ,map_zero,
    mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp [mul_comm]

theorem powered (f : Family I K m D) (t : ℕ) (σ : K →+* F) (p : Point C (σ.comp τ))
    (i : Entries I t) :
    p.den^(t*D) * Prime.word t (evaluate σ p.x f) i =
      Prime.combine (σ ∘ coefficients C τ f t) (basis p.a p.z) i := by
  rw [collect,Prime.word,tensor]
  simp only [evaluate,Fintype.prod_sum,prod_mul_distrib,concatenate,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  have e := product p (concat w) 0
  rw [Fin.val_zero,pow_zero,mul_one] at e
  rw [mul_left_comm,e,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [State.value,raw,column,basis,endpoint,map_mul,map_prod,RingHom.comp_apply]
  ring

theorem reduce (f : Family I K m D) (t : ℕ) (σ : K →+* F) (p : Point C (σ.comp τ))
    (i : Entries I t) :
    Prime.word t (evaluate σ p.x f) i = Prime.combine (σ ∘ coefficients C τ f t)
      (fun j => basis p.a p.z j / p.den^(t*D)) i := by
  rw [Prime.combine]
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,eq_div_iff (pow_ne_zero _ p.nz),mul_comm]
  exact powered C τ f t σ p i

end AtgCheck.Transfer.Chart
