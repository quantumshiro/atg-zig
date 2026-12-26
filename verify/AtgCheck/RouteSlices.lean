import AtgCheck.RouteFactorization

/-! Equality to the unfactored input, entry by entry, for every
output string and both rectangular endpoint indices. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Space
variable (S : Space J K) {r t : ℕ} {T : Labels (Letters r t)} {single : Bool}

namespace Presentation
variable {S} (D : Presentation S A T) [Fintype J] [Fintype K] [Fintype A] (p : Pick S)

lemma order (single : Bool) :
    ((D.script p single).product single).stages =
      (chronological r t).reverse.map ((D.script p single).gate single) := by
  simp only [Script.product,chronological,List.reverse_append,List.map_append,
    List.map_reverse,List.map_ofFn,Function.comp_def]

lemma layers (h : D.Rules single) (x : T.Entry) (l : List (Letters r t))
    (u : p.bank.Store A) :
    ((D.script p single).product single).layers (D.assigned single) x
      (l.map ((D.script p single).gate single)) u =
    ((l.map (D.factors (T.recorded x))).prod * D.input)
      (p.store A u) (T.endpoint false x) := by
  induction l generalizing u with
  | nil =>
    rw [List.map_nil,Scheme.layers,List.map_nil,List.prod_nil,Matrix.one_mul]
    rfl
  | cons i l ih =>
    rw [List.map_cons,Scheme.layers,List.map_cons,List.prod_cons,Matrix.mul_assoc,Matrix.mul_apply]
    simp only [D.factor p h,ih]
    exact Fintype.sum_equiv (p.store A) _ _ (fun _ => rfl)

theorem restored (h : D.Rules single) :
    ((D.script p single).product single).output (D.assigned single) = D.tensor := by
  funext x
  rw [Scheme.output,D.order,tensor,slice,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [D.layers p h]
  exact Fintype.sum_equiv (p.store A) _ _ (fun _ => rfl)

end Presentation
end Space
end AtgCheck.Route
