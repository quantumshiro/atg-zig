import AtgCheck.TagRouteMove

/-! Canonical finite labels for the sites, demand coordinates and links of a ball. The price test is transported in both directions, preserving the exact discrepancy. -/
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

namespace Chart
variable [Fintype X] [Fintype D] [Fintype E]
abbrev Id (A : Type) [Fintype A] := Fin (Fintype.card A)
def label (A : Type) [Fintype A] := Fintype.equivFin A
def decode (v : D → ℝ) : Id D → ℝ := v ∘ (label D).symm

def edge (f : E → X × X) := (Equiv.prodCongr (label X) (label X)) ∘ f ∘ (label E).symm
def port := Equiv.sumCongr (label D) (label E)

omit [Fintype D] in
lemma connected (B : Ball X D E) (u v : Id X) :
    Relation.ReflTransGen (Adjacent (edge B.link)) u v := by
  obtain ⟨a,rfl⟩ := (label X).surjective u
  obtain ⟨b,rfl⟩ := (label X).surjective v
  induction B.connected a b with
  | refl => exact .refl
  | @tail b c _ e ih =>
    obtain ⟨i,h⟩ := e
    refine .tail ih ⟨label E i,?_⟩
    rcases h with h|h <;> simp [edge,h]

def view (B : Ball X D E) : Ball (Id X) (Id D) (Id E) where
  pair := edge B.pair
  link := edge B.link
  length := decode B.length
  nonneg _ := B.nonneg _
  connected := connected B

lemma forward {p : Price ℚ X} (a : B.Pass x p ε) :
    (view B).Pass (decode x) (p.pull (label X).symm) ε := by
  refine ⟨a.slack,fun i => ?_,fun j => ?_⟩
  · simpa [Ball.span,view,edge,decode] using a.equality ((label D).symm i)
  simpa [Ball.span,view,edge,decode] using a.cap ((label E).symm j)

lemma reverse {p : Price ℚ (Id X)} (a : (view B).Pass (decode x) p ε) :
    B.Pass x (p.pull (label X)) ε := by
  refine ⟨a.slack,fun i => ?_,fun j => ?_⟩
  · simpa [Ball.span,view,edge,decode] using a.equality (label D i)
  simpa [Ball.span,view,edge,decode] using a.cap (label E j)

lemma discrepancy (B : Ball X D E) (x : D → ℝ) :
    (view B).discrepancy (decode x) = B.discrepancy x := by
  obtain ⟨_,a⟩ := B.attained x
  obtain ⟨_,b⟩ := (view B).attained (decode x)
  exact ((view B).test_le (forward a)).antisymm (B.test_le (reverse b))

end Chart
end Motif

end AtgCheck.TagRoute
