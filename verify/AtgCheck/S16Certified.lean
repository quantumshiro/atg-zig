import AtgCheck.S16Assemble

/-! One certificate at one embedding suffices for the entire infinite
place, including the other embedding of a complex pair. -/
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


def Certified (P : Bound I) (d h : ℕ) (M : ℝ) (X : I → ℂ) (w : ℝ) :=
  ∃ a : Factor P d h M, a.value = X ∧ a.price ≤ w

def conjugated (X : I → ℂ) (i : I) := conj (X i)

def Factor.conjugated (a : Factor P d h M) : Factor P d h M where
  value := Transfer.conjugated a.value
  price := a.price
  params := a.params
  cert := {
    φ := a.cert.φ
    z := fun j => conj (a.cert.z j)
    represents := fun i => by
      simp [Transfer.conjugated,a.cert.represents i,MvPolynomial.eval₂_eq]
    valid := a.cert.valid }
  fits := ⟨a.fits.degree,a.fits.mass,fun j => by simpa using a.fits.assignment j⟩

omit [Fintype I] in
theorem Certified.conj (f : Certified P d h M X w) : Certified P d h M (conjugated X) w := by
  obtain ⟨a,rfl,h⟩ := f
  exact ⟨a.conjugated,rfl,h⟩

omit [Fintype I] in
theorem Certified.increase {N : ℝ} (f : Certified P d h M X w) (e : M ≤ N) :
    Certified P d h N X w := by
  obtain ⟨a,rfl,h⟩ := f
  exact ⟨⟨a.price,a.value,a.params,a.cert,
    ⟨a.fits.degree,a.fits.mass,fun j => (a.fits.assignment j).trans e⟩⟩,rfl,h⟩

theorem conjugate_delta (X Y : I → ℂ) :
    fro (conjugated X - conjugated Y) = fro (X-Y) := by
  simp [square_eq,square,conjugated,←map_sub]

omit [Fintype I] in
theorem real_integer (h : ∀ i, DivBy (X i) 0) : conjugated X = X := by
  funext i
  obtain ⟨c,e⟩ := h i
  simp [conjugated,e]

omit [NumberField K] in
theorem conjugates {σ τ : Trace.Emb K} (place : mk τ = mk σ)
    (h : fro (X - τ ∘ x) ≤ δ) (real : conjugated X = X) :
    fro (X - σ ∘ x) ≤ δ := by
  rcases mk_eq_iff.mp place with rfl|rfl
  · exact h
  have p := conjugate_delta X (τ ∘ x)
  rw [real] at p
  exact p.le.trans h

omit [NumberField K] in
theorem representatives {σ τ : Trace.Emb K} (place : mk τ = mk σ)
    (cert : Certified P d h M X w) (close : fro (τ ∘ x - X) ≤ e) :
    ∃ Y, Certified P d h M Y w ∧ fro (σ ∘ x - Y) ≤ e := by
  rcases mk_eq_iff.mp place with rfl|rfl
  · exact ⟨X,cert,close⟩
  exact ⟨_,cert.conj,(conjugate_delta (τ ∘ x) X).le.trans close⟩

end AtgCheck.Transfer
