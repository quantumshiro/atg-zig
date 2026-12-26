import AtgCheck.Flats
import OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-! Applying the upstream diagonal law to the particular coherent family
selected in Flats, in every finite dimension. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence Tensor TensorRate Schanuel TensorPrice
open scoped Classical Pointwise

theorem convex_diagonal_law : TensorRate.FlatLaw := TensorRate.FlatLaw.holds

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] {I : Type} [Fintype I]

theorem selected_width (g : I → E) :
    (selectPrice E).width g = W (Finset.univ.image g) := by
  let := PriceCorrespondence.holds
  let := Patch.of_prerequisites convex_diagonal_law
  exact Patch.width _ (selected_distance E) g

theorem selected_label (g : I → E) (J : Type) [Finite J] [Nonempty J] :
    (selectPrice E) (Raw.label ℚ g J).obj = W (Finset.univ.image g) * bits J := by
  rw [Price.label, selected_width]

theorem selected_product (L : I → Type) [∀ i, Fintype (L i)]
    (g : ∀ i, L i → E) (J : I → Type) [∀ i, Finite (J i)] [∀ i, Nonempty (J i)] :
    (selectPrice E) (∏ i, (Raw.label ℚ (g i) (J i)).obj) =
      ∑ i, W (Finset.univ.image (g i)) * bits (J i) := by
  rw [Price.prod _ _ _ (fun i _ => Raw.label_ne _ _ _)]
  exact Finset.sum_congr rfl fun i _ => selected_label _ _

theorem segment_sum (x : E) (v : List E) :
    W (v.foldl (fun t y => t + ({0, y} : Finset E)) {x}) = (v.map fun y => ‖y‖).sum := by
  suffices h : ∀ (t : Finset E), t.Nonempty →
      W (v.foldl (fun t y => t + ({0, y} : Finset E)) t) = W t + (v.map fun y => ‖y‖).sum by
    rw [h {x} (Finset.singleton_nonempty _), W_singleton, zero_add]
  induction v with
  | nil => simp
  | cons y ys ih =>
    intro t ht
    rw [List.foldl_cons, ih _ (ht.add (Finset.insert_nonempty ..)), W_add ht (Finset.insert_nonempty ..),
      W_pair, dist_zero_left, List.map_cons, List.sum_cons, add_assoc]

end AtgCheck
