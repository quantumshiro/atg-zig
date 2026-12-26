import AtgCheck.ProbeJoins

/-! Fixed sampler graphs on lists of slots, pulled back to arbitrary matchings. Unoccupied inputs are skipped. The incidence bound and degree advice are independent of the matching. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G : Type} {m : G → ℕ} {a : G → ℕ} {D E : ℕ}

abbrev Slot {G : Type} (m : G → ℕ) := Σ g, Fin (m g)

structure Positions (X G : Type) (m : G → ℕ) where
  src : X → Slot m
  dst : X → Slot m
  src_inj : Function.Injective src
  dst_inj : Function.Injective dst
  same : ∀ i, (src i).1 = (dst i).1

abbrev Samplers (m a : G → ℕ) (D E : ℕ) :=
  ∀ g, Joins.Advice (m g) (a g) D E

namespace Samplers
variable (A : Samplers m a D E)

def edge (u v : Slot m) :=
  ∃ (g : G) (i j : Fin (m g)), u = ⟨g,i⟩ ∧ v = ⟨g,j⟩ ∧ (A g).edge i j

def query (u : Slot m) (i : Fin D) : Slot m :=
  ⟨u.1,(A u.1).ports.dest u.2 i⟩

theorem witness {u v : Slot m} (h : edge A u v) : ∃ i, query A u i = v := by
  obtain ⟨g,i,j,rfl,rfl,h⟩ := h
  obtain ⟨s,e⟩ := (A g).ports.cover h
  exact ⟨s,congrArg (Sigma.mk g) e⟩

variable [Fintype G]

def row (m : G → ℕ) (g : G) := univ.image (Sigma.mk g (β:=fun i => Fin (m i)))

omit [Fintype G] in
lemma row_mem (x : Slot m) (g : G) : x ∈ row m g ↔ x.1 = g := by
  obtain ⟨h,i⟩ := x
  refine ⟨?_,?_⟩
  · intro f
    obtain ⟨_,_,e⟩ := mem_image.mp f
    exact congrArg Sigma.fst e.symm
  · intro e
    change h=g at e
    subst h
    exact mem_image_of_mem _ (mem_univ i)

lemma inward (x : Slot m) :
    (univ.filter fun y => edge A y x).card ≤ E := by
  obtain ⟨g,i⟩ := x
  let v := Sigma.mk g (β:=fun i => Fin (m i))
  refine le_trans ?_ ((card_image_le (f:=v)).trans ((A g).bounded i))
  apply card_le_card
  intro y hy
  obtain ⟨u,v,w,rfl,e,h⟩ := (mem_filter.mp hy).2
  cases e
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype G] in
lemma row_cover (g : G) : Covers (edge A) (row m g) (a g) := by
  intro s hs a₁ t ht a₂
  let j := Sigma.mk g (β:=fun i => Fin (m i))
  let part (u : Finset (Slot m)) := univ.filter fun i => j i ∈ u
  have ample (u : Finset (Slot m)) (h : u ⊆ row m g) : u.card ≤ (part u).card := by
    refine le_trans ?_ (card_image_le (f:=j) (s:=part u))
    apply card_le_card
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h hy)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  obtain ⟨i,hi,w,hw,b⟩ := (A g).sampler _ (subset_univ _) (a₁.trans (ample s hs))
    _ (subset_univ _) (a₂.trans (ample t ht))
  exact ⟨j i,(mem_filter.mp hi).2,j w,(mem_filter.mp hw).2,g,i,w,rfl,rfl,b⟩

end Samplers

namespace Positions
variable (p : Positions X G m) (A : Samplers m a D E)

def edge (x y : X) := Samplers.edge A (p.dst x) (p.src y)

def inverse (x : X) (u : Slot m) : X := if h : ∃ y, p.src y = u then h.choose else x

lemma inverse_src (x y : X) : p.inverse x (p.src y) = y := by
  unfold inverse
  rw [dif_pos (show ∃ z, p.src z = p.src y from ⟨y,rfl⟩)]
  exact p.src_inj (Exists.choose_spec (show ∃ z, p.src z = p.src y from ⟨y,rfl⟩))

def ports : Ports (p.edge A) D where
  dest x i := p.inverse x (Samplers.query A (p.dst x) i)
  cover {x y} e := by
    obtain ⟨i,h⟩ := Samplers.witness A e
    exact ⟨i,by rw [h,inverse_src]⟩

variable [Fintype X] [Fintype G]

def board (pos : ∀ g, 0 < a g) : Board X where
  G := G
  group x := (p.src x).1
  size := m
  a := a
  positive := pos
  edge := p.edge A
  degree := D
  ports := p.ports A
  sample g := by
    apply occupied (Samplers.row_cover A g) p.src p.dst _ _ p.src_inj.injOn p.dst_inj.injOn
    · exact fun _ h => (Samplers.row_mem ..).mpr (mem_filter.mp h).2
    · exact fun x h => (Samplers.row_mem ..).mpr ((p.same x).symm.trans (mem_filter.mp h).2)

end Positions

end AtgCheck.Probe
