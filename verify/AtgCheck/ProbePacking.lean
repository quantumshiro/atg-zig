import AtgCheck.ProbeScan

/-! Summing the unused-mark bound over groups and signed directions. The layout keeps occurrences distinct even when two demand pairs have identical endpoints. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {l : ℕ}

structure Board (X : Type) [Fintype X] where
  G : Type
  [groups : Fintype G]
  group : X → G
  size : G → ℕ
  a : G → ℕ
  positive : ∀ g, 0 < a g
  edge : X → X → Prop
  degree : ℕ
  ports : Ports edge degree
  sample : ∀ g, Covers edge (univ.filter (fun i => group i = g)) (a g)

attribute [instance] Board.groups

variable [Fintype X] (mark : X → Option (Axis k))

def marked := univ.filter fun i => mark i ≠ none

namespace Board
variable (B : Board X)

def Good (w : Chain X l) :=
  Linked B.edge w ∧ (∃ g, ∀ i, B.group (w i) = g) ∧
    ∃ u, ∀ i, mark (w i) = some u

def select (l : ℕ) := Greedy.scan (B.Good mark) (B.ports.candidates l)

lemma packed [NeZero l] : Packing (B.Good mark) (B.select mark l) :=
  packing B.ports _ fun _ h => h.1

variable {mark B} {S : Finset (Chain X l)}

def unused (B : Board X) (mark : X → Option (Axis k)) (S : Finset (Chain X l))
    (y : B.G × Axis k) :=
  univ.filter (fun i => B.group i = y.1 ∧ mark i = some y.2 ∧ i ∉ Greedy.used S)

lemma leftover [NeZero l] (h : Packing (B.Good mark) S) (y : B.G × Axis k) :
    (B.unused mark S y).card < 2*B.a y.1*l := by
  by_contra! large
  have incl : B.unused mark S y ⊆ univ.filter (fun i => B.group i = y.1) :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  obtain ⟨w,e,r⟩ := (B.sample _).chain (B.positive _) incl (NeZero.pos _) large
  obtain ⟨i,m⟩ := h.maximal w ⟨e,⟨y.1,fun i => (mem_filter.mp (r i)).2.1⟩,
    ⟨y.2,fun i => (mem_filter.mp (r i)).2.2.1⟩⟩
  exact (mem_filter.mp (r i)).2.2.2 m

theorem count [NeZero l] (h : Packing (B.Good mark) S) :
    (marked mark).card ≤ S.card * l + 4*k*l*(∑ g, B.a g) := by
  have incl : marked mark ⊆ Greedy.used S ∪ univ.biUnion (B.unused mark S) := by
    intro x hx
    by_cases hx' : x ∈ Greedy.used S
    · exact mem_union_left _ hx'
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hx).2
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨(B.group x,u),mem_univ _,mem_filter.mpr ⟨mem_univ x,rfl,hu,hx'⟩⟩)
  refine (card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add (Greedy.budget S) (card_biUnion_le.trans ?_)))
  refine (sum_le_sum (s:=univ) (fun y _ => (leftover h y).le)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    smul_eq_mul,Axis]
  rw [mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem count_real [NeZero l] (h : Packing (B.Good mark) S) :
    ((marked mark).card:ℝ) ≤ (S.card:ℝ)*l + 4*k*l*(∑ g, (B.a g:ℝ)) := by
  exact_mod_cast count h

end Board

end AtgCheck.Probe
