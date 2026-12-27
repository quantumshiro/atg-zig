import AtgCheck.TagRouteSeparate

/-! The routing identity of §13 for a finite network run on all input pins. All valid descriptors are integral products times one dyadic scalar, including the discarded class. -/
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

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

abbrev Outputs (ok : D.Code → Prop) := {z : D.Code // D.valid ok z}

def power (ok : D.Code → Prop) (z : D.Outputs ok) := (D.record z.val).exponent

def equation (ok : D.Code → Prop) (x : ∀ i, Y i) :=
  ∑ z : D.Outputs ok, (2:ℚ)^D.power ok z * ∏ i, (D.tensor z.val i (x i):ℚ)

lemma terms (ok : D.Code → Prop) :
    Fintype.card (D.Outputs ok) ≤ 2^(Fintype.card I * (4*(l+1)*b)) :=
  le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) D.count.le

lemma level (ok : D.Code → Prop) (z : D.Outputs ok) :
    |D.power ok z| ≤ (l*(p.slope*p.mass):ℕ) :=
  (D.record z.val).level p z.property.1

lemma restrict (ok : D.Code → Prop) (a : D.agrees ok) (x : ∀ i, Y i) :
    S.value x = D.equation ok x := by
  rw [D.separate ok a]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro z hz
    rw [publicScale,if_neg (fun t => hz ⟨⟨z,t⟩,rfl⟩),zero_mul]
  intro z
  rw [publicScale,if_pos z.property]
  rfl

theorem split {f : (∀ i, Y i) → ℚ} {c U : ℕ} (h : Runs f S)
    (safe : Chain.safe p l U c) (ok : D.Code → Prop) (a : D.agrees ok) :
    ∃ G : (∀ i, Y i) → ℤ, ∃ L : (∀ i, Y i) → ℚ,
      (∀ x, f x = (2:ℚ)^(c*U) * G x + L x + D.equation ok x) ∧
      ∀ x, |L x| ≤ (2:ℚ)^(-((c*U:ℕ):ℤ)) := by
  obtain ⟨T,h₀,h₁⟩ := h.contraction
  rw [← h₀]
  have eq : D.equation ok = T.state l := (funext (D.restrict ok a)).symm.trans h₁.symm
  rw [eq]
  exact T.split safe

end Stage.Display
end Digit

end AtgCheck.TagRoute
