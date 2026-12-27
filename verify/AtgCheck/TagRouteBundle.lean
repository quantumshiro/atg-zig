import AtgCheck.TagRouteHarness

/-! Independent motifs concatenate by disjoint union of their bit indices. Contracting the concatenated supply is the product of the individual contractions. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Cable
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (A : Cable k)

variable [Fintype J] (B : J → Cable k)

def bundle : Cable k where
  Bit := Σ i, (B i).Bit
  endAt i := (B i.1).endAt i.2

def unfoldPins : (bundle B).Pins ≃ (∀ i, (B i).Pins) where
  toFun x i j := x ⟨i,j⟩
  invFun y i := y i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem pieces (x : (bundle B).Pins) :
    (bundle B).delta x = ∏ i, (B i).delta (unfoldPins B x i) := by
  rw [delta]
  split
  next e =>
    exact (prod_eq_one fun i _ => if_pos (show (B i).equal (unfoldPins B x i) from
      fun j => e ⟨i,j⟩)).symm
  next h =>
    obtain ⟨⟨i,j⟩,u⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (show (B i).delta (unfoldPins B x i) = 0 from
      if_neg (fun z => u (z j)))).symm

theorem contract (f : ∀ i, (B i).Pins → ℤ) :
    (∑ x, (bundle B).delta x * ∏ i, f i (unfoldPins B x i)) =
      ∏ i, ∑ y, (B i).delta y*f i y := by
  rw [Fintype.prod_sum,← (unfoldPins B).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [pieces,prod_mul_distrib]

theorem localPins (j : J) :
    ((bundle B).layout φ).Local ((B j).layout φ) (fun x => unfoldPins B x j) :=
  fun _ _ _ h i => h ⟨j,i⟩

end Cable

end AtgCheck.TagRoute
