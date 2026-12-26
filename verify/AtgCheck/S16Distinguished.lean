import AtgCheck.S16ArchTail

/-! The two alternatives at the distinguished embedding. In the
congruence case the norm bound is only needed for the target itself. -/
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

namespace Arch

def integral (y : I → ℤ) (K : Type) [Ring K] := fun i => (y i:K)

omit [NumberField K] [Fintype I] in
@[simp] theorem integer (z : I → ℤ) (σ : Trace.Emb K) :
    σ ∘ integral z K = integral z ℂ := by ext; simp [integral]

def Distinguished (P : Bound I) (d h q : ℕ) (M w p H g : ℝ)
    (X : I → ℂ) (x : I → K) (τ : Trace.Emb K) :=
  (fro X ≤ (2:ℝ)^|bits I| ∧ fro (X - τ ∘ x) ≤ (2:ℝ)^(-(p^((5:ℝ)⁻¹)))) ∨
  ∃ (H₀ : ℝ) (Z : I → ℤ), p ≤ H₀ ∧ H₀ ≤ H ∧
    Certified P d h M (integral Z ℂ) (w+1) ∧
    (∀ i, DivBy (integral Z ℂ i - X i) q) ∧ fro (integral Z ℂ) ≤ (2:ℝ)^H₀ ∧
    fro (integral Z ℂ - τ ∘ x) ≤ (2:ℝ)^(-(H₀/g^4))

variable {p : ℝ} {τ : Trace.Emb K}

def Aim (P : Bound I) (d h q t k : ℕ) (M w H : ℝ)
    (X Y : I → ℂ) (x y : I → K) (τ : Trace.Emb K) :=
  (∀ i, DivBy (Y i - X i) q) ∧
  (∀ σ : Trace.Emb K, Certified P d h M (σ ∘ y) (w+1)) ∧
  Bulk y H ∧ (∀ v : FinPlace K, ∀ i, v.abv (y i) ≤ Height.maximum x (.fin v)) ∧
  ∀ σ : Trace.Emb K, mk σ = mk τ →
    fro (ideal Y t - σ ∘ Power.corrected t k x y) ≤ (2:ℝ)^(-(q:ℝ))

lemma saving {H₀ : ℝ} (hp : 2 ≤ H₀) (hq : (q:ℝ) ≤ H₀)
    (hg : 0 < g) (hs : g ≤ 1/8) (ht : 1 ≤ t) :
    (t:ℝ)+(H₀+1)*t-((Power.limit g t:ℝ)+1)*(H₀/g^4) ≤ -(q:ℝ) := by
  have e : 3 ≤ 1/g^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have f : (3:ℝ)*t*H₀ ≤ ((Power.limit g t:ℝ)+1)*(H₀/g^4) := by
    calc
      _ ≤ 1/g^2 * t * H₀ := by gcongr
      _ = g^2*t*(H₀/g^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Power.above g t).le (by positivity)
  have a : (1:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

theorem aim (F : Framework P X w)
    (condition : Distinguished P d h q M w p H g X x τ)
    (price : ∀ σ : Trace.Emb K, Certified P d h M (σ ∘ x) (w+1))
    (size : Bulk x H) (hg : 0 < g) (hs : g ≤ 1/8) (ht : 1 ≤ t)
    (hH : p ≤ H) (hp : 2 ≤ p) (hq : (q:ℝ) ≤ p)
    (plain_bits : (t:ℝ)+(|bits I|+1)*t+q ≤ p^((5:ℝ)⁻¹)) :
    ∃ (Y : I → ℂ) (y : I → K), Aim P d h q t (Power.limit g t) M w H X Y x y τ := by
  rcases condition with ⟨hx,close⟩ | ⟨H₀,Z,lo,hi,cert,grid,hy,close⟩
  · refine ⟨X,x,fun i => by simpa using DivBy.zero (q:ℤ),price,size,
      fun v i => Height.at_place x (.fin v) i,?_⟩
    intro σ place
    have local_close := conjugates place.symm close (real_integer (Trace.entries F))
    rw [show σ ∘ Power.corrected t (Power.limit g t) x x = ideal (σ ∘ x) t from
      (funext (Power.map σ t _ x x)).trans (Power.plain _ _ _)]
    exact (plain t hx local_close (abs_nonneg _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  refine ⟨integral Z ℂ,integral Z K,grid,fun σ => by rw [integer];exact cert,
    bulk_integer (integer Z) (hy.trans <| Real.rpow_le_rpow_of_exponent_le
      (by norm_num) hi) (hp.trans hH),fun v i => ?_,?_⟩
  · exact v.isNonarchimedean.apply_intCast_le_one.trans (Height.one _ _)
  intro σ place
  have real : conjugated (integral Z ℂ) = integral Z ℂ := by ext; simp [conjugated,integral]
  have near := conjugates place.symm close real
  rw [show σ ∘ Power.corrected t (Power.limit g t) x (integral Z K) =
      Power.corrected t (Power.limit g t) (σ ∘ x) (σ ∘ integral Z K) from
      funext (Power.map σ t _ x _),integer]
  exact (to_target t _ hy near (by linarith) (div_nonneg (by linarith) (by positivity))).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (saving (hp.trans lo) (hq.trans lo) hg hs ht))

end Arch
end AtgCheck.Transfer
