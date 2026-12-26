import AtgCheck.ProbeGrid

/-! Each point has at most 1+2k same-column neighbors. Ties and tile links add only their own incidence in the same layer. Counting a repeated link once suffices. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N : ℕ} {d D : ℕ} [Fintype C]

def neighbors (R : C → C → Prop) (x : C) := univ.filter fun y => R x y

lemma mem_neighbors {R : C → C → Prop} {x y : C} : y ∈ neighbors R x ↔ R x y := by
  simp [neighbors]

def Degree (R : C → C → Prop) (d : ℕ) :=
  ∀ x, (neighbors R x).card ≤ d

namespace Degree
variable {R T : C → C → Prop}

lemma functional (h : ∀ x y z, R x y → R x z → y=z) : Degree R 1 := by
  intro x
  rw [card_le_one]
  exact fun y hy z hz => h x y z (mem_neighbors.mp hy) (mem_neighbors.mp hz)

lemma union (r : Degree R d) (t : Degree T D) :
    Degree (fun x y => R x y ∨ T x y) (d+D) := by
  intro x
  rw [show neighbors (fun x y => R x y ∨ T x y) x = neighbors R x ∪ neighbors T x by
    ext; simp only [mem_neighbors,mem_union]]
  exact (card_union_le ..).trans (Nat.add_le_add (r x) (t x))

lemma lift {Y : Type} [Fintype Y] (r : Degree R d) :
    Degree (fun x y : C × Y => R x.1 y.1 ∧ x.2 = y.2) d := by
  intro x
  refine le_trans ?_ ((card_image_le (f:=fun c => (c,x.2))).trans (r x.1))
  apply card_le_card
  intro y hy
  obtain ⟨a,b⟩ := mem_neighbors.mp hy
  exact mem_image.mpr ⟨y.1,mem_neighbors.mpr a,Prod.ext rfl b⟩

end Degree

namespace Grid
variable (g : Grid C n N)

def Moves (x y : C) := ∃ i, x = g.src i ∧ y = g.dst i

lemma moves : Degree g.Moves 1 := by
  apply Degree.functional
  rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,e,rfl⟩
  exact congrArg _ (g.inputs e)

lemma moves_rev : Degree (fun x y => g.Moves y x) 1 := by
  apply Degree.functional
  rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,e⟩
  exact congrArg _ (g.outputs e)

def across (x y : C) := (g.ties x y ∨ g.ties y x) ∨ g.Moves x y ∨ g.Moves y x

omit [Fintype C] in
lemma near {x y : Site C k} (h : (g.network k).Near x y) :
    x.1=y.1 ∨ g.across x.1 y.1 ∧ x.2=y.2 := by
  obtain ⟨i,h⟩ := h
  change g.core x y i ∨ g.core y x i at h
  unfold across Moves
  cases i <;> simp only [core] at h <;> grind

theorem bounded (f : Degree g.ties d) (b : Degree (fun x y => g.ties y x) D) :
    (g.network k).bounded (1+2*k + ((d+D)+(1+1))) := by
  have vertical : Degree (fun x y : Site C k => x.1=y.1) (1+2*k) := by
    intro x
    refine le_trans ?_ (card_image_le (s:=univ) (f:=Prod.mk x.1 (β:=Layer k)) |>
      fun b => b.trans_eq (by simp [Layer,Axis,add_comm]))
    apply card_le_card
    intro y hy
    have e := mem_neighbors.mp hy
    exact mem_image.mpr ⟨y.2,mem_univ _,Prod.ext e rfl⟩
  have horizontal : Degree g.across ((d+D)+(1+1)) :=
    (f.union b).union (g.moves.union g.moves_rev)
  intro x
  refine (card_le_card ?_).trans ((vertical.union horizontal.lift) x)
  intro y hy
  exact mem_neighbors.mpr (g.near (mem_filter.mp hy).2)

end Grid

end AtgCheck.Probe
