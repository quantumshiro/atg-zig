import AtgCheck.TagRouteBatch

/-! Converting an actual disjoint family into a paid transition. Coverage is checked before returning any supply bits. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

namespace Batch
variable [Fintype J] {A : J → Scope I} (F : ∀ i, Port (A i) Z P)
  (T : Pile A)

variable [Fintype I] [Fintype Z]
def post (scope : ∀ i, Rules.Local (A i) q U.r U.b)
    (cost : 0 < U.b) (tree : (U.r:ℝ)*U.b ≤ U.C)
    (hn : 0 < n) (hw : 0 < w)
    (d : ∀ z i j, (∃ a, (F i).axis a = some z) → (∃ a, (F j).axis a = some z) → i=j)
    (width : ∀ i a, (T.action i).consume a ≤ ⌈U.α⌉₊*w)
    (cover : T.covered p) :
    Post Z P q n w U p (T.gross U.C n w p) 0 1 where
  bill := bill F T U
  enough z := (unique F T z (d z) (fun i => (scope i).pairs) width).trans_eq (one_mul _).symm
  flow i := by
    simp only [Pile.gross,bill,Pi.zero_apply,Pi.add_apply,Pi.sub_apply]
    have : T.take i ≤ p.pending i := cover i
    omega
  cost := by
    simp only [Pile.gross,add_sub_cancel_left,div_mul_cancel₀ _
      (show (n:ℝ)*w ≠ 0 by positivity)]
    exact value F T scope cost tree w

end Batch

variable [Fintype J] {A : J → Scope I}
  {G : Rules.Environment A q n U.r U.b D.R} {R : U.Plan D.w L H}

structure Dock {size : ℕ} {B R : ℝ} (G : Rules.Environment A q n size B R) (Z : Type) (P : Params) where
  port : ∀ i, Port (A i) Z P
  anchor : Z → J
  inside : ∀ z i, (∃ a, (port i).axis a = some z) → anchor z ∈ G.extent i

namespace Dock
variable (K : Dock G Z P)

lemma separate (x : I → ℝ) (z : Z) (i j : G.Selected x)
    (a : ∃ d, (K.port i).axis d = some z) (b : ∃ d, (K.port j).axis d = some z) : i = j := by
  by_contra e
  have t := Harvest.independent G.extent (Harvest.failed A x U.ε).toList
    i i.property j j.property (fun d => e (Subtype.ext d))
  exact disjoint_left.mp t (K.inside z _ a) (K.inside z _ b)

omit [Fintype J] in
lemma cut (R : U.Plan D.w L H) (v : U.Valid D) : R.used ≤ ⌈U.α⌉₊*D.w := by
  exact_mod_cast (R.bounds v).2.trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil U.α) (Nat.cast_nonneg D.w))

end Dock
end Traffic

end AtgCheck.TagRoute
