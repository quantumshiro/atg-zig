import AtgCheck.ChainExecution

/-! Exact charged steps of the finite RAM counter. A menu chooses
one alternative and all of its active bits, even on rejected paths. -/
namespace AtgCheck.Chain.Search

abbrev Menus := List (List ℕ)
abbrev Choice (m : List ℕ) := Σ i : Fin m.length, Fin (m.get i) → Bool
abbrev Assignment (ms : Menus) := (i : Fin ms.length) → Choice (ms.get i)

def radix (m : List ℕ) := (m.map fun k => 2^k).sum
def count (ms : Menus) := (ms.map radix).prod

theorem choices (m : List ℕ) : Fintype.card (Choice m) = radix m := by
  simp only [Choice, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, radix]
  conv => rhs; rw [← List.ofFn_get m, List.map_ofFn, List.sum_ofFn]
  rfl

theorem assignments (ms : Menus) : Fintype.card (Assignment ms) = count ms := by
  simp only [Assignment, Fintype.card_pi, choices, count]
  conv => rhs; rw [← List.ofFn_get ms, List.map_ofFn, List.prod_ofFn]
  rfl

abbrev Batch := List (ℕ × Menus)
def work (b : Batch) := (b.map fun r => count r.2 * r.1).sum
abbrev Tick (b : Batch) :=
  Σ i : Fin b.length, Assignment (b.get i).2 × Fin (b.get i).1

theorem ticks (b : Batch) : Fintype.card (Tick b) = work b := by
  simp only [Tick, Fintype.card_sigma, Fintype.card_prod, assignments, Fintype.card_fin, work]
  conv => rhs; rw [← List.ofFn_get b, List.map_ofFn, List.sum_ofFn]
  rfl

abbrev Plan := Batch × Batch
def cost (p : Plan) := work p.1 + work p.2

theorem charged (p : Plan) : Fintype.card (Tick p.1 ⊕ Tick p.2) = cost p := by
  rw [Fintype.card_sum, ticks, ticks, cost]

def prefer (a b : Plan) := if cost b < cost a then b else a
def best (a : Plan) (xs : List Plan) := xs.foldl prefer a

theorem minimum (a : Plan) (xs : List Plan) :
    best a xs ∈ a :: xs ∧ ∀ p ∈ a :: xs, cost (best a xs) ≤ cost p := by
  induction xs generalizing a with
  | nil => simp [best]
  | cons b xs ih =>
    have hb : prefer a b ∈ [a,b] ∧ cost (prefer a b) ≤ cost a ∧
        cost (prefer a b) ≤ cost b := by
      unfold prefer
      split <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> grind
    obtain ⟨hm,hl⟩ := ih (prefer a b)
    change best (prefer a b) xs ∈ _ ∧ ∀ p ∈ _, cost (best (prefer a b) xs) ≤ _
    have h := hl _ (List.mem_cons_self ..)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at *
    grind

end AtgCheck.Chain.Search
