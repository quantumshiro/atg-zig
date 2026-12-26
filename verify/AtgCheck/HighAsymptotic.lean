import AtgCheck.HighBound

/-! Theorem 6.1 along any filter, so passing to an unbounded subsequence
does not change the result. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type*} [RCLike K] {l : Filter ι} {m : Mode}
    {N : ι → ℕ} {h : ι → ℕ} {b : ι → Bundle E}
    {x : ∀ i, (b i).Index → K} {c : ι → ℝ} {R : ℝ}

theorem high_precision (hm : Valid m) (large : Tendsto N l atTop)
    (support : ∀ᶠ i in l, (b i).On s)
    (load : ∀ᶠ i in l, (b i).load ≤ R * N i)
    (accurate : ∀ q, ∀ᶠ i in l, Near m (q * N i) (h i) ((b i).Y K) (x i))
    (price : ∀ᶠ i in l, 0 ≤ c i ∧ Cost W s (tensorObj (b i).layout (x i)) (c i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (b i).charge W ≤
      c i + W s * precisionCost m (h i) + ε * N i := by
  intro ε he
  obtain ⟨q,n₀,bound⟩ := estimate K m hm s R ε he
  filter_upwards [large.eventually (eventually_ge_atTop n₀),support,load,accurate q,price]
    with i hn hs hl ha hp
  exact bound _ hn _ hs hl _ _ ha _ hp.1 hp.2

theorem sublinear_fee (hm : Valid m) (large : Tendsto N l atTop)
    (support : ∀ᶠ i in l, (b i).On s)
    (load : ∀ᶠ i in l, (b i).load ≤ R * N i)
    (accurate : ∀ q, ∀ᶠ i in l, Near m (q * N i) (h i) ((b i).Y K) (x i))
    (price : ∀ᶠ i in l, 0 ≤ c i ∧ Cost W s (tensorObj (b i).layout (x i)) (c i))
    (fee : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, precisionCost m (h i) ≤ δ * N i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (b i).charge W ≤ c i + ε * N i := by
  intro ε he
  have hw := W_nonneg s
  have hw' : 0 < W s + 1 := by positivity
  have half := half_pos he
  filter_upwards [high_precision hm large support load accurate price _ half,
    fee _ (div_pos half hw')] with i hi hf
  have lim := mul_le_mul_of_nonneg_left hf hw'.le
  rw [← mul_assoc,mul_div_cancel₀ _ hw'.ne'] at lim
  linarith [fee_nonneg m (h i)]

theorem absolute (large : Tendsto N l atTop) (support : ∀ᶠ i in l, (b i).On s)
    (load : ∀ᶠ i in l, (b i).load ≤ R * N i)
    (accurate : ∀ q : ℕ, ∀ᶠ i in l, ∀ j, ‖(b i).Y K j - x i j‖ ≤ ((2:ℝ)^(q*N i))⁻¹)
    (price : ∀ᶠ i in l, 0 ≤ c i ∧ Cost W s (tensorObj (b i).layout (x i)) (c i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (b i).charge W ≤ c i + ε * N i := by
  simpa [precisionCost] using
    high_precision (m := none) (h := fun _ => 0) trivial large support load accurate price

theorem divisible {D : ℕ} (hd : Valid (some D)) {r : ι → ℝ}
    (large : Tendsto N l atTop) (support : ∀ᶠ i in l, (b i).On s)
    (load : ∀ᶠ i in l, (b i).load ≤ R * N i)
    (rate : ∀ q : ℕ, ∀ᶠ i in l, (q * N i : ℕ) ≤ r i)
    (errors : ∀ᶠ i in l, ∀ j, ∃ e : K, ‖e‖ ≤ (D:ℝ)^(-r i) ∧
        Grid D (-(h i:ℤ)) e ∧ Grid D (⌈r i⌉₊ : ℤ) ((b i).Y K j - x i j - e))
    (price : ∀ᶠ i in l, 0 ≤ c i ∧ Cost W s (tensorObj (b i).layout (x i)) (c i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (b i).charge W ≤
      c i + W s * Real.logb 2 (2 + h i) + ε * N i := by
  refine high_precision (h := h) hd large support load ?_ price
  intro q
  filter_upwards [rate q,errors] with i hi he
  intro j
  obtain ⟨e,small,den,high⟩ := he j
  exact units_law.forward K D hd _ _ (r i) hi _ _ small den high

end AtgCheck.High
