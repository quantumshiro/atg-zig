import AtgCheck.FeedbackChannelMap

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Deterministic per-factor checks and signed accepting counts.
All public fields and messages are fixed before the independent
local assignments are chosen. Invalid assignments have zero weight. -/

structure Local (F X : Type) (l : ℕ) where
  Choice : F → Type
  [finite : ∀ i, Fintype (Choice i)]
  test : ∀ i, X → Word l → Choice i → Prop
  score : ∀ i, X → Word l → Choice i → ℝ

attribute [instance] Local.finite

namespace Local
variable {F X : Type} {l : ℕ} (m : Local F X l)

abbrev History := ∀ i, m.Choice i

def ok (x : X) (z : Word l) (t : m.History) := ∀ i, m.test i x z (t i)

def value (i : F) (x : X) (z : Word l) :=
  ∑ r, if m.test i x z r then m.score i x z r else 0

variable [Fintype F]

theorem expand (x : X) (z : Word l) :
    ∏ i, m.value i x z =
      ∑ t : {t // m.ok x z t}, ∏ i, m.score i x z (t.1 i) := by
  rw [show (∏ i, m.value i x z) = ∑ t : m.History,
      (if m.ok x z t then ∏ i, m.score i x z (t i) else 0) from ?_]
  · rw [←sum_filter,sum_subtype _ (show ∀ t, t ∈ univ.filter (m.ok x z)
      ↔ m.ok x z t by simp)]
  simp only [value,Fintype.prod_sum,Fintype.prod_ite_zero,ok]
  apply sum_congr rfl
  intro t _
  by_cases h : ∀ i, m.test i x z (t i) <;> simp only [h,if_false]

end Local

/-- A checker with one canonical realization for each valid receipt
induces an equivalence whether or not the receipt type is inhabited. -/
def verified {U R : Type} {valid : U → Prop} {ok : R → Prop}
    (read : {u // valid u} → R) (sound : ∀ u, ok (read u))
    (unique : ∀ r, ok r → ∃! u, read u = r) : {u // valid u} ≃ {r // ok r} :=
  Equiv.ofBijective (fun u => ⟨read u,sound u⟩)
    (by
      constructor
      · intro u v e
        exact (unique (read v) (sound v)).unique (congrArg Subtype.val e) rfl
      intro r
      obtain ⟨u,h,_⟩ := unique _ r.2
      exact ⟨u,Subtype.ext h⟩)

end AtgCheck.Feedback
