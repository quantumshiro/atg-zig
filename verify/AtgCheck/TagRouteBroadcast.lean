import AtgCheck.TagRoutePhysical

/-! Copying an order word over connected local links. The root determines every copy and each word is counted once. Charging all links gives a uniform bound for any core spanning tree. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

def Broadcast (B : Ball X D E) (f : X → Y) :=
  ∀ i, f (B.link i).1 = f (B.link i).2

lemma Broadcast.agree {f : X → Y} (a : Broadcast B f) (x y : X) : f x = f y := by
  induction B.connected x y with
  | refl => rfl
  | @tail y z _ e ih =>
    obtain ⟨i,h⟩ := e
    have d := a i
    rcases h with h|h <;> rw [h] at d
    · exact ih.trans d
    exact ih.trans d.symm

theorem unique_copies (B : Ball X D E) (root : X) (y : Y) :
    ∃! f : X → Y, Broadcast B f ∧ f root = y := by
  refine ⟨fun _ => y,⟨fun _ => rfl,rfl⟩,?_⟩
  intro f d
  exact funext fun x => (d.1.agree x root).trans d.2

theorem tree [Fintype E] {r : ℕ} (c : Fintype.card E ≤ r)
    (k : ∀ i, B.length i ≤ b) (p : 0 ≤ b) (S : Finset E) (m : ℕ) :
    (∑ i ∈ S, B.length i*m) ≤ r*b*m := by
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have d := sum_le_card_nsmul S B.length b (fun i _ => k i)
  rw [nsmul_eq_mul] at d
  exact d.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ _).trans c)) p)

end Motif

end AtgCheck.TagRoute
