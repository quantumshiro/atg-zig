import AtgCheck.S16Archimedean

/-! Specializations to plane values, to the rank of a single
flattening, and to ordinary complex values on a line. -/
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

open Schanuel TensorPrice TensorRate Growth
open scoped Topology

namespace Arch

lemma target_size {S : Type} (B : Bundle S) :
    fro (B.Y ℂ) ≤ (2:ℝ)^|bits B.Index| := by
  have h (i) : ‖B.Y ℂ i‖ ≤ (2:ℝ)^(0:ℝ) := by
    rcases Barrier.binary B i (K:=ℂ) with e|e <;> simp [e]
  exact (coordinates h).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by simpa using le_abs_self (bits B.Index)))

def Candidate {S : Type} (B : Bundle S) (P : Bound B.Index)
    (s : Finset (InfinitePlace K)) (d h q : ℕ) (M w p H Q g : ℝ) :=
  ∃ (x : B.Index → K) (τ : Trace.Emb K),
    Height.size x ≤ H ∧
    (∀ σ : Trace.Emb K, Certified P d h M (σ ∘ x) (w+1)) ∧
    (fro (B.Y ℂ - τ ∘ x) ≤ (2:ℝ)^(-(p^((5:ℝ)⁻¹))) ∨
    ∃ (H₀ : ℝ) (Z : B.Index → ℤ), p ≤ H₀ ∧ H₀ ≤ H ∧
      Certified P d h M (integral Z ℂ) (w+1) ∧
      (∀ i, DivBy (integral Z ℂ i - B.Y ℂ i) q) ∧ fro (integral Z ℂ) ≤ (2:ℝ)^H₀ ∧
      fro (integral Z ℂ - τ ∘ x) ≤ (2:ℝ)^(-(H₀/g^4))) ∧
    mk τ ∉ s ∧ 0 < Multiplier.mass s ∧ H/g^4 ≤ Multiplier.mass s*Q ∧
    ∀ v ∈ s, ∃ (σ : Trace.Emb K) (Y : B.Index → ℂ), mk σ = v ∧
      Certified P d h M Y (w-g) ∧ fro (σ ∘ x - Y) ≤ (2:ℝ)^(-Q)

theorem witness {S : Type} {B : Bundle S} {P : Bound B.Index}
    {s : Finset (InfinitePlace K)} {p : ℝ} (F : Framework P (B.Y ℂ) w)
    (c : Candidate B P s d h q M w p H Q g) :
    Witness B.Index s d h q M w p H Q g := by
  obtain ⟨x,τ,size,price,special,rest⟩ := c
  exact ⟨P,B.Y ℂ,x,τ,F,size,price,special.imp_left (fun u => ⟨target_size B,u⟩),rest⟩

structure Limits (J : Scale) (I K : ℕ → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (d h : ℕ → ℕ) (p H Q M g : ℕ → ℝ) : Prop where
  size : Poly J (fun i => bits (I i))
  rank : Poly J (fun i => Real.logb 2 (finrank ℚ (K i)))
  disc : Poly J (fun i => threshold (K i))
  prec : Super J p
  height : ∀ᶠ i in atTop, p i ≤ H i
  lower : PositiveGap J g
  small : Tendsto g atTop (𝓝 0)
  selected : Envelope J none Q
  degree : Poly J (fun i => (d i:ℝ))
  mass : Envelope J none (fun i => (h i:ℝ))
  params : ∃ D, Envelope J (some D) M
  pos : ∀ᶠ i in atTop, 0 ≤ M i

variable {J : Scale} {I K : ℕ → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  {d h : ℕ → ℕ} {p H Q M g : ℕ → ℝ}

theorem Limits.excludes [∀ i, Fintype (I i)] (u : Limits J I K d h p H Q M g) :
    ∀ᶠ i in atTop, ∀ (s : Finset (InfinitePlace (K i))) (w : ℝ),
      ¬ Witness (I i) s (d i) (h i) (precision (p i)) (M i) w (p i) (H i) (Q i) (g i) :=
  archimedean u.size u.rank u.disc u.prec u.height u.lower u.small u.selected
    u.degree u.mass u.params.choose_spec u.pos

/-- Theorem 16.4. -/
theorem plane {B : ℕ → Bundle Plane} (u : Limits J (fun i => (B i).Index) K d h p H Q M g) :
    ∀ᶠ i in atTop, ∀ s : Finset (InfinitePlace (K i)), ∀ R, (B i).On R → W R ≤ 3 →
      ¬ Candidate (B i) (Laurent.Bound (B i).layout) s (d i) (h i) (precision (p i))
        (M i) ((B i).charge W) (p i) (H i) (Q i) (g i) :=
  u.excludes.mono fun _ stop s _ on hw c => stop s _ (witness (Framework.plane _ on hw) c)

/-- Theorem 16.5. No spectral flat is used for the cut. -/
theorem cut {S : ℕ → Type} {B : ∀ i, Bundle (S i)}
    (u : Limits J (fun i => (B i).Index) K d h p H Q M g) :
    ∀ᶠ i in atTop, ∀ s : Finset (InfinitePlace (K i)), ∀ f : S i → Bool,
      ¬ Candidate (B i) (CutLaw.bound (B i).layout f) s (d i) (h i) (precision (p i))
        (M i) (CutLaw.charge (B i) f) (p i) (H i) (Q i) (g i) :=
  u.excludes.mono fun _ stop s f c => stop s _ (witness (Framework.cut _ f) c)

/-- Archimedean half of Corollary 16.9. -/
theorem line {B : ℕ → Bundle ℝ} (u : Limits J (fun i => (B i).Index) K d h p H Q M g) :
    ∀ᶠ i in atTop, ∀ s : Finset (InfinitePlace (K i)), ∀ R, (B i).On R → W R ≤ 3 →
      ¬ Candidate (B i) (Euclidean.bound (B i).layout) s (d i) (h i) (precision (p i))
        (M i) ((B i).charge W) (p i) (H i) (Q i) (g i) :=
  u.excludes.mono fun _ stop s _ on hw c => stop s _ (witness (Framework.line _ on hw) c)

end Arch
end AtgCheck.Transfer
