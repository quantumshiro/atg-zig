import AtgCheck.TagRouteLines

/-! The one-permutation length bound without an external ledger hypothesis. Both the charges and the reserve follow from the actual schedule and the ordered choices. -/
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

structure Statement where
  lines : Lines
  low : ℕ
  high : ℕ

def Statement.more (A : Statement) := A.low+A.high

def reserve (Z : Type) [Fintype Z] (D : Settings) (U : Rules) :=
  Lines.reserve Z (D.steps*bank U D.w)

open Settings
variable [NeZero l] {A : Layout P.M n N k l} {F : Rules.ScopeFamily A U D}
  {R : U.Plan D.w L H}

namespace Depot
variable [Fintype Z] [NeZero n] (K : Depot F Z) (h : D.Good A)
  (v : U.Valid D) (tree : (U.r:ℝ)*U.b ≤ U.C) (o : F.Choices R)

local notation "T" => Rules.ScopeFamily.policy h v o

def invoice : Statement :=
  let b := (K.book h v tree o).bill
  ⟨Lines.finish (D.steps*bank U D.w) b (run T).pending,b.low,b.high⟩

theorem settled (i : Item n N k) :
    let a := (K.book h v tree o).bill
    (run T).pending i + a.take i + a.closed i = D.input.source i + a.back i := by
  simpa using (K.book h v tree o).flow i

theorem cost :
    let A := K.invoice h v tree o
    A.lines.gross P D.w ≤ total T*((n:ℝ)*D.w)+2*P.M*reserve Z D U+
      price U*A.more := by
  let a := K.book h v tree o
  have e := a.cost
  change a.bill.value P P.atom D.w ≤ ((run T).paid-0)*_+price U*a.bill.more at e
  change (Lines.finish _ a.bill (run T).pending).gross P D.w ≤
    total T*((n:ℝ)*D.w)+2*P.M*reserve Z D U+price U*a.bill.more
  rw [Lines.physical P D.w _ a.enough,total,Ledger.finish,add_mul,Ledger.load,
    Post.direct (NeZero.pos n) h.mesh.width,reserve]
  linarith only [e]

variable [NeZero N] [NeZero k]

theorem main :
    let A := K.invoice h v tree o
    A.lines.gross P D.w ≤ 10*((n:ℝ)*D.w)+2*P.M*reserve Z D U+
      price U*A.more := by
  have e := K.cost h v tree o
  have d : total T ≤ 10 := by linarith only [h.normalized T]
  exact e.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right d (by positivity))
    le_rfl) le_rfl)

end Depot
end Traffic

end AtgCheck.TagRoute
