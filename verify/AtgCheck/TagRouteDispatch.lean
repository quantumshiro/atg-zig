import AtgCheck.TagRoutePosting

/-! The actual flow for each core step or probe substep, determined by the chosen ordered histogram representatives. -/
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

variable [Fintype J] {A : J → Scope I}
  {G : Rules.Environment A q n U.r U.b D.R} {R : U.Plan D.w L H}

namespace Dock
variable (K : Dock G Z P)

variable [Fintype I] [Fintype Z]

def emit (v : U.Valid D) (tree : (U.r:ℝ)*U.b ≤ U.C)
    (reg : Box.Regular q n D.H) (hn : 0 < n) (hw : 0 < D.w) (hg : 0 < D.g)
    (ts : D.stop/2 ≤ t) (f : G.Resolver R) (i : ℕ) (p : Ledger I) :
    Post Z P q n D.w U p (G.update f t i p) 0 1 := by
  have hσ := half_pos D.pos
  have h := Box.feasible q (hσ.trans_le ts) (p.nn D.w)
  have y : Family.Box q (p.rounded q D.g D.w t) := Mesh.feasible h hg
  let z := f i _ y
  have b := z.paid v h y (fun j => (Mesh.accuracy h hg j).trans v.error)
  have cover := b.available hw v.ticks hσ ts reg (R.bounds v).2 v.enough
  let a : Post Z P q n D.w U p (z.pile.gross U.C n D.w p) 0 1 :=
    Batch.post (fun j : G.Selected _ => K.port j) z.pile
      (fun j => G.local_bounds j) v.cost tree hn hw (K.separate _)
      (fun j d => (b.local_drop j).width d |>.trans (cut R v)) cover
  rw [Rules.Environment.update,dif_pos y]
  simpa only [zero_add,add_zero,Pile.perform] using
    a.join (Post.settle hn hw _ D.H)

end Dock
end Traffic

end AtgCheck.TagRoute
