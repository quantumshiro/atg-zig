import AtgCheck.TagRouteEnvironment

/-! From a selected family of canonical books and ordered choices to actual disjoint replacements. Every choice has the same structural width budget and the same decrease. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Rules
open Motif
variable {U : Rules} {D : Settings} {w : ℕ}

variable [Fintype J] {A : J → Scope I} {q : I → Atom} {x y : I → ℝ}
  {r : ℕ} {R : ℝ}

namespace Environment
variable {L H : ℕ} {G : Environment A q n U.r U.b D.R} {P : U.Plan D.w L H}

def chosen (G : Environment A q n r b R) (y : I → ℝ) (ε : ℝ) :=
  Harvest.select G.extent A y ε

abbrev Selected (G : Environment A q n U.r U.b D.R) (y : I → ℝ) := ↥(G.chosen y U.ε)

structure Round (G : Environment A q n U.r U.b D.R) (P : U.Plan D.w L H) (y : I → ℝ) where
  trial : ∀ j : G.Selected y, Trial (A j).ball ((A j).values y) U.h U.q U.s
    P.m L H U.C (Codes.fee U.C U.h)
  order : ∀ j : G.Selected y, (trial j).book.Orders P.copies

lemma start (G : Environment A q n U.r U.b D.R) (P : U.Plan D.w L H)
    (v : U.Valid D) (hy : Family.Box q y) : Nonempty (G.Round P y) := by
  have e (i : G.Selected y) : Nonempty (Trial (A i).ball ((A i).values y)
      U.h U.q U.s P.m L H U.C (Codes.fee U.C U.h)) := by
    have h := G.local_bounds i
    have a := h.bounds y hy
    have := h.many
    exact Motif.choose P.books (h.small v) v.ticks v.quantum (fun j => (a j).1)
      (fun j => (a j).2) (h.bad v (Harvest.failing G.extent A i.property))
  let t := fun i => Classical.choice (e i)
  exact ⟨⟨t,fun i => Classical.choice ((t i).any _)⟩⟩

variable (z : G.Round P y)

def Round.pile : Pile (fun j : G.Selected y => A j) :=
  ⟨fun j => (z.trial j).record (z.order j)⟩

theorem Round.paid (v : U.Valid D) (hx : Family.Box q x) (hy : Family.Box q y)
    (err : ∀ i, |x i-y i| ≤ 1/(U.h:ℝ)) :
    z.pile.Paid x U.h U.s P.used U.C := by
  refine ⟨fun j => (G.local_bounds j).pairs.trans v.room,?_,?_⟩
  · intro j
    have b := G.local_bounds j
    exact (z.trial j).saves (fun i => (b.bounds x hx i).1)
      (fun i => (b.bounds y hy i).1) (close _ (by positivity) err) _
  intro i j k a b
  by_contra f
  have e := Harvest.independent G.extent (Harvest.failed A y U.ε).toList
    j j.property k k.property (fun h => f (Subtype.ext h))
  exact disjoint_left.mp e (G.touch i _ a) (G.touch i _ b)

theorem numerous (G : Environment A q n U.r U.b D.R) (v : U.Valid D)
    (grid : 0 < D.g) (hy : Family.Box q y) (u : U.η ≤ a)
    (fail : ¬ Settings.scoreTest D.g A y ≤ D.g*(a*n)) :
    U.density*n ≤ Fintype.card (G.Selected y) := by
  unfold Selected
  rw [Fintype.card_coe]
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg n))
    (Nat.cast_nonneg D.g)
  exact Harvest.many G.extent A G.span G.overlap G.count
    (fun j => (G.local_bounds j).bound hy v.cost) v.cost grid v.small.le v.total v.fine
      (lt_of_le_of_lt d (lt_of_not_ge fail))

end Environment
end Rules

end AtgCheck.TagRoute
