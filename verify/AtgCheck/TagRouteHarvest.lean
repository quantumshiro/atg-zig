import AtgCheck.TagRouteSingleton

/-! A greedy independent family of failing balls. The algorithm scans the list once, skipping a root precisely when its ball overlaps a selected ball. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Harvest
variable (F : J → Finset X) {S : Finset J} {r T : ℕ}

def Clear (S : Finset J) (i : J) := ∀ j ∈ S, Disjoint (F i) (F j)
def Free (S : Finset J) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j)
def Hit (S : Finset J) (i : J) := i ∈ S ∨ ∃ j ∈ S, ¬ Disjoint (F i) (F j)

def scan : List J → Finset J
  | [] => ∅
  | i::l => let S := scan l; if Clear F S i then insert i S else S

lemma picked (l : List J) : ∀ i ∈ scan F l, i ∈ l := by
  induction l with
  | nil => simp [scan]
  | cons j l ih =>
    rw [scan]
    split
    · intro i e
      rcases mem_insert.mp e with rfl|d
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih _ d)
    intro i e
    exact List.mem_cons_of_mem _ (ih i e)

lemma independent (l : List J) : Free F (scan F l) := by
  induction l with
  | nil => simp [scan,Free]
  | cons a l ih =>
    rw [scan]
    split
    next c =>
      intro i b j d h
      rcases mem_insert.mp b with rfl|g <;> rcases mem_insert.mp d with rfl|f
      · contradiction
      · exact c _ f
      · exact (c _ g).symm
      exact ih _ g _ f h
    exact ih

lemma hit (l : List J) : ∀ i ∈ l, Hit F (scan F l) i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [scan]
    split
    next c =>
      intro i h
      rcases List.mem_cons.mp h with rfl|d
      · exact Or.inl (mem_insert_self ..)
      rcases ih _ d with g|⟨j,e,f⟩
      · exact Or.inl (mem_insert_of_mem g)
      exact Or.inr ⟨j,mem_insert_of_mem e,f⟩
    next c =>
      intro i h
      rcases List.mem_cons.mp h with rfl|d
      · rw [Clear] at c
        push Not at c
        exact Or.inr c
      exact ih _ d

variable [Fintype J]

def watch (F : J → Finset X) (x : X) := univ.filter (fun i => x ∈ F i)

def touches (F : J → Finset X) (j : J) := insert j ((F j).biUnion (watch F))

lemma cover {i : J} (a : Hit F S i) : i ∈ S.biUnion (touches F) := by
  apply mem_biUnion.mpr
  rcases a with h|⟨j,h,d⟩
  · exact ⟨i,h,mem_insert_self ..⟩
  obtain ⟨x,b,c⟩ := not_disjoint_iff.mp d
  exact ⟨j,h,mem_insert_of_mem (mem_biUnion.mpr ⟨x,c,mem_filter.mpr ⟨mem_univ _,b⟩⟩)⟩

theorem lower (a : ∀ j, (F j).card ≤ r) (b : ∀ x, (watch F x).card ≤ T)
    (B : Finset J) : B.card ≤ (scan F B.toList).card * (1+r*T) := by
  have e : B ⊆ (scan F B.toList).biUnion (touches F) :=
    fun _ h => cover F (hit F _ _ (mem_toList.mpr h))
  refine (card_le_card e).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro j _
  refine (card_insert_le ..).trans ?_
  have d := card_biUnion_le_card_mul (F j) (watch F) T (fun x _ => b x)
  exact (Nat.add_le_add_right (d.trans (Nat.mul_le_mul_right _ (a j))) _).trans_eq
    (Nat.add_comm ..)

end Harvest

end AtgCheck.TagRoute
