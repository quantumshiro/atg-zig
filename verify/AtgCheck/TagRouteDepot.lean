import AtgCheck.TagRouteDispatch

/-! The structural cost of one tested action. On the probe branch the old grid determines one fixed set of links through the whole restoration loop. -/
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

open Settings
variable [NeZero l] {A : Layout P.M n N k l} {F : Rules.ScopeFamily A U D}
  {R : U.Plan D.w L H}

structure Depot (F : Rules.ScopeFamily A U D) (Z : Type) where
  plain : Dock F.plain Z P
  probe (s : ℝ) (x : Distances n N k) : Dock (F.probe s x) Z P

namespace Depot
variable [Fintype Z] [NeZero n] (K : Depot F Z) (h : D.Good A)
  (v : U.Valid D) (tree : (U.r:ℝ)*U.b ≤ U.C) (o : F.Choices R)

local notation "T" => Rules.ScopeFamily.policy h v o

def core (b : ℕ) (hs : D.stop ≤ s) (i : ℕ) (p : State n N k) :
    Post Z P P.atom n D.w U p ((T).reduce b s i p) 0 1 :=
  K.plain.emit v tree h.reg (NeZero.pos n) h.mesh.width h.grid
    ((half_le_self D.pos.le).trans hs) (o.core b s) i p

def probePost (b : ℕ) (hs : D.stop ≤ s) (p : State n N k) :
    Post Z P P.atom n D.w U p (Settings.probe T b s p) 0 (D.m*(D.L*1)) := by
  have ts (j) : D.stop/2 ≤ (Restore.route p s D.m).time D.m j := by
    exact (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (half_pos (D.pos.trans_le hs)).le))
  exact Post.restore (NeZero.pos n) h.mesh.width h.mesh.steps
    (D.review A s p) ((T).check b s p)
    (fun j _ => (K.probe s (D.grid P s p)).emit v tree h.reg (NeZero.pos n)
      h.mesh.width h.grid (ts j) (o.live b s p j))
    D.L D.H (A.probesFor s (D.grid P s p)).card s p

def actPost (b : ℕ) (hs : D.stop ≤ s) (i : ℕ) (p : State n N k) :
    Post Z P P.atom n D.w U p (act T b s i p) 0 (1+D.m*D.L) := by
  rw [act]
  split
  · exact (K.probePost h v tree o (b*D.L+i) hs p).pad (by rw [mul_one];omega)
  exact (K.core h v tree o b hs i p).pad (Nat.le_add_right ..)

end Depot
end Traffic

end AtgCheck.TagRoute
