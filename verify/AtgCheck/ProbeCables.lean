import AtgCheck.ProbeDegree

/-! Packing the sparse joins beside the fixed identifications. Every actual column is identified by a side and a slot, with disjoint external slots at both ends. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G : Type} {m : G → ℕ} {a : G → ℕ} {D E n N : ℕ}

abbrev Port (n : ℕ) {G : Type} (m : G → ℕ) := Fin n ⊕ Slot m
abbrev Column (n : ℕ) {G : Type} (m : G → ℕ) := Bool × Port n m

structure Harness (n : ℕ) {G : Type} (m : G → ℕ) where
  wire : Port n m → Port n m → Prop
  outgoing : ∀ x y z, wire x y → wire x z → y=z
  incoming : ∀ x y z, wire y x → wire z x → y=z

def inColumn (n : ℕ) (u : Slot m) : Column n m := (true,.inr u)
def outColumn (n : ℕ) (u : Slot m) : Column n m := (false,.inr u)
def enter (m : G → ℕ) (i : Fin n) : Column n m := (false,.inl i)
def exit (m : G → ℕ) (i : Fin n) : Column n m := (true,.inl i)

namespace Harness
variable (T : Harness n m) (A : Samplers m a D E)

def fixed (x y : Column n m) := x.1 = false ∧ y.1 = true ∧ T.wire x.2 y.2

def join (x y : Column n m) :=
  ∃ u v, x = outColumn n u ∧ y = inColumn n v ∧ Samplers.edge A u v

def ties (x y : Column n m) := T.fixed x y ∨ join A x y

variable [Fintype G]

lemma ahead : Degree T.fixed 1 := by
  apply Degree.functional
  rintro x y z ⟨_,hy,fy⟩ ⟨_,hz,fz⟩
  exact Prod.ext (hy.trans hz.symm) (T.outgoing _ _ _ fy fz)

lemma back : Degree (fun x y => T.fixed y x) 1 := by
  apply Degree.functional
  rintro x y z ⟨hy,_,fy⟩ ⟨hz,_,fz⟩
  exact Prod.ext (hy.trans hz.symm) (T.incoming _ _ _ fy fz)

lemma next : Degree (join (n:=n) A) D := by
  intro x
  by_cases h : ∃ u, x = outColumn n (m:=m) u
  · obtain ⟨u,rfl⟩ := h
    refine le_trans ?_ ((card_image_le (s:=univ)
      (f:=fun i => inColumn n (Samplers.query A u i))).trans_eq (by simp))
    apply card_le_card
    intro y hy
    obtain ⟨r,v,e,rfl,b⟩ := mem_neighbors.mp hy
    have eq : u=r := Sum.inr.inj (congrArg Prod.snd e)
    subst r
    obtain ⟨i,g⟩ := Samplers.witness A b
    exact mem_image.mpr ⟨i,mem_univ _,congrArg _ g⟩
  · have z : neighbors (join (n:=n) A) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨u,_,e,_⟩ := mem_neighbors.mp hy
      exact h ⟨_,e⟩
    rw [z,card_empty]
    exact Nat.zero_le _

lemma prev : Degree (fun x y : Column n m => join A y x) E := by
  intro x
  by_cases h : ∃ u, x = inColumn n (m:=m) u
  · obtain ⟨u,rfl⟩ := h
    refine le_trans ?_ ((card_image_le (f:=outColumn n)).trans (Samplers.inward A u))
    apply card_le_card
    intro y hy
    obtain ⟨r,v,e,t,b⟩ := mem_neighbors.mp hy
    have eq : u=v := Sum.inr.inj (congrArg Prod.snd t)
    subst v
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,b⟩,e.symm⟩
  · have z : neighbors (fun x y : Column n m => join A y x) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨_,v,_,e,_⟩ := mem_neighbors.mp hy
      exact h ⟨v,e⟩
    rw [z,card_empty]
    exact Nat.zero_le _

lemma outgoing_ties : Degree (T.ties A) (1+D) := T.ahead.union (next A)
lemma incoming_ties : Degree (fun x y => T.ties A y x) (1+E) := T.back.union (prev A)

end Harness

end AtgCheck.Probe
