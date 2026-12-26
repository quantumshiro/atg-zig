import AtgCheck.S16Integrality
import AtgCheck.S16Entropy
import AtgCheck.S16Modular

/-! Reassemble a dyadic remainder and a small analytic error into
the precise format excluded by Lemma 16.2. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

theorem assemble {R : Type} [Fintype R] [Nonempty R]
    (F : Framework P X w) (p : Products R P t d h M (t*(w-g/2)))
    (Z : Entries I t → ℂ) (grid : ∀ i, DivBy (Z i) q)
    (equiv : ∀ i, DivBy (Y i - X i) q)
    (small : fro (ideal Y t - (Z+p.value)) ≤ ε) :
    Growth.Decomposable I t q (Fintype.card R) d h M g (ε^2) := by
  let G := Z - (ideal Y t - ideal X t)
  let L := ideal Y t - (Z + p.value)
  refine ⟨X,P,w,F,R,inferInstance,inferInstance,rfl,p,G,L,?_,?_,?_⟩
  · unfold G L
    abel
  · intro i
    exact (grid i).add (Trace.congruent (Trace.entries F) equiv i).neg
  rw [square_eq] at small
  exact (Real.sqrt_le_iff.mp small).2

/-- A retained product per signed choice of two masks and embedding. -/
theorem assemble_arch (s : Finset (InfinitePlace K)) (ι : InfinitePlace K)
    (outside : ι ∉ s) (positive : 0 < Multiplier.mass s)
    (F : Framework P X w) (equiv : ∀ i, DivBy (Y i - X i) q)
    (integral : ∀ v : FinPlace K, ∀ i, v.abv (y i) ≤ Height.maximum x (.fin v))
    (hg : 0 ≤ g) (slack : 2*k*(1+g) ≤ t*g/2)
    (a b v : Trace.Chosen s → Factor P d h M)
    (hx : ∀ σ, (a σ).price ≤ w+1) (hy : ∀ σ, (b σ).price ≤ w+1)
    (hv : ∀ σ, (v σ).price ≤ w-g)
    (ha : ∀ σ, (a σ).value = σ.val ∘ x) (hb : ∀ σ, (b σ).value = σ.val ∘ y)
    (special : ∀ σ : Trace.Emb K, mk σ = ι →
      fro (ideal Y t - σ ∘ Power.corrected t k x y) ≤ δ)
    (all : ∀ σ : Trace.Emb K, fro (σ ∘ Power.corrected t k x y) ≤ (2:ℝ)^H)
    (selected : ∀ σ : Trace.Chosen s, fro (σ.val ∘ Power.corrected t k x y -
      Power.selected t k (σ.val ∘ x) (σ.val ∘ y) (v σ).value) ≤ e)
    (hA : 0 ≤ A) (hd : 0 ≤ δ) (he : 0 ≤ e) (hM : (2:ℝ)^U ≤ M)
    (limit : threshold K ≤ Multiplier.mass s * U - A - q - t * Height.debt x)
    (err : (finrank ℚ K:ℝ)*(δ + (2:ℝ)^(-A)*2^H + 2^U*e) ≤ ε) :
    Growth.Decomposable I t q (Fintype.card (Trace.Chosen s × Power.Word t k)) d h M g
      (ε^2) := by
  let _ := Trace.places s positive
  obtain ⟨ξ,f,r⟩ := Multiplier.arch ι s hA limit
  have rest (σ : Trace.Rest s) : ‖σ.val ξ - Trace.expected ι σ.val‖ ≤ (2:ℝ)^(-A) := by
    simpa only [Trace.expected,radius,if_neg σ.property] using f σ.val
  have chosen (σ : Trace.Chosen s) : ‖σ.val ξ‖ ≤ (2:ℝ)^U := by
    have ne : mk σ.val ≠ ι := fun h => outside (h ▸ σ.property)
    simpa [focus,radius,ne,σ.property] using f σ.val
  let c (σ : Trace.Chosen s) := -σ.val ξ
  have hc (σ) : ‖c σ‖ ≤ M := by simpa [c] using (chosen σ).trans hM
  let p := Power.menu t k a b v c hc hx hy hv hg slack
  apply assemble F p _ (Trace.corrected_grid integral r) equiv
  unfold p
  rw [Power.menu_value]
  simp_rw [ha,hb]
  exact (Trace.bound _ outside (by positivity) (by positivity)
    (by positivity) hd he rest chosen all special selected).trans err

end AtgCheck.Transfer
