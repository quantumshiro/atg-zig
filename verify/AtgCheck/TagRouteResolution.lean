import AtgCheck.TagRouteRound

/-! Every resolution of the finite histogram choices gives a certified state transition. The transition is only demanded to be effective on a failed test. -/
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

variable [Fintype I] {p : Ledger I}

theorem Round.drop (z : G.Round P (p.rounded q D.g D.w t))
    (v : U.Valid D) (hn : 0 < n) (hw : 0 < D.w) (hg : 0 < D.g)
    (ts : D.stop/2 ≤ t) (unit : t ≤ 1) (reg : Box.Regular q n D.H)
    (u : U.η ≤ a)
    (fail : ¬ Settings.scoreTest D.g A (p.rounded q D.g D.w t) ≤ D.g*(a*n)) :
    (z.pile.perform q n D.w D.H U.C p).capped D.w D.H ∧
      (z.pile.perform q n D.w D.H U.C p).score q n D.w t ≤ p.score q n D.w t - D.γ := by
  have hσ := half_pos D.pos
  have h := Box.feasible q (hσ.trans_le ts) (p.nn D.w)
  have y := Mesh.feasible h hg
  have k := P.bounds v
  have b := z.paid v h y (fun i => (Mesh.accuracy h hg i).trans v.error)
  exact b.drop hn hw v.ticks hσ ts unit reg (G.numerous v hg y u fail) v.positive.le
    v.dose.le k.1 k.2 v.enough v.smooth v.drop

abbrev Resolver (G : Environment A q n U.r U.b D.R) (P : U.Plan D.w L H) :=
  ∀ (_ : ℕ) (y : I → ℝ), Family.Box q y → G.Round P y

omit [Fintype I] in
lemma resolves (G : Environment A q n U.r U.b D.R) (P : U.Plan D.w L H)
    (v : U.Valid D) : Nonempty (G.Resolver P) :=
  ⟨fun _ _ h => Classical.choice (G.start P v h)⟩

def update (G : Environment A q n U.r U.b D.R) {P : U.Plan D.w L H}
    (f : G.Resolver P) (t : ℝ) (i : ℕ) (p : Ledger I) : Ledger I :=
  let y := p.rounded q D.g D.w t
  if h : Family.Box q y then (f i y h).pile.perform q n D.w D.H U.C p else p

theorem reduces (G : Environment A q n U.r U.b D.R)
    (v : U.Valid D) (hn : 0 < n) (hw : 0 < D.w) (hg : 0 < D.g)
    (ts : D.stop/2 ≤ t) (unit : t ≤ 1) (reg : Box.Regular q n D.H)
    (u : U.η ≤ a) (f : G.Resolver P) :
    Ledger.Reduces q n D.w D.H t D.γ
      (fun p => Settings.scoreTest D.g A (p.rounded q D.g D.w t) ≤ D.g*(a*n)) (G.update f t) := by
  constructor
  intro i p _ fail
  have h : Family.Box q (p.rounded q D.g D.w t) := Mesh.feasible (Box.feasible q ((half_pos D.pos).trans_le ts) (p.nn D.w)) hg
  rw [update,dif_pos h]
  exact Round.drop _ v hn hw hg ts unit reg u fail

end Environment
end Rules

end AtgCheck.TagRoute
