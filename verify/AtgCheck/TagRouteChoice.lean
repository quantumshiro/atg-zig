import AtgCheck.TagRouteFibers

/-! Restrict the successor list to histograms attained by some word. The increment bound therefore holds even on settings with cancellation at all external entries. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Blocks
open Histogram
variable (A : Blocks p)

abbrev Choice := { h : A.Code // (A.fiber h).Nonempty }

lemma card : Fintype.card A.Choice ≤ ∏ i, (A.n i+1)^Fintype.card (A.label i).Letter := by
  rw [← A.codes]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

lemma select (h : A.Choice) : ∃ w : A.Word, A.hist w = h.val := by
  obtain ⟨w,hw⟩ := h.property
  exact ⟨w,(mem_filter.mp hw).2⟩

lemma choice (h : A.Code) (x : A.Input) (e : A.weight h x ≠ 0) :
    (A.fiber h).Nonempty := by
  by_contra! t
  simp [weight,t] at e

end Blocks

namespace Fusion
variable [Fintype I] (F : Fusion p I)
abbrev Choices := ∀ i, (F.unit i).Choice
def profile (h : F.Choices) : F.Codes := fun i => (h i).val

lemma inject : Function.Injective F.profile := fun _ _ e =>
  funext fun i => Subtype.ext (congrFun e i)

lemma change (h : F.Choices) :
    |∑ i, (F.unit i).shift (h i).val| ≤ (p.slope*p.mass:ℕ) := by
  choose w hw using fun i => (F.unit i).select (h i)
  have eq : F.all.hist (F.join w) = F.code (F.profile h) := by
    rw [F.hist]
    exact congrArg F.code (funext hw)
  change |∑ i, (F.unit i).shift (F.profile h i)| ≤ _
  rw [← F.shifts,← eq,F.all.exponent]
  exact F.all.tray.exponent_bound _

end Fusion
end Digit

end AtgCheck.TagRoute
