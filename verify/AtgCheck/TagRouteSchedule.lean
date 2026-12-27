import AtgCheck.TagRouteResolution

/-! The complete finite schedule, with no abstract descent hypothesis. The only inputs are a bounded layout, structural parameters, template advice and the choices of ordinary and correction digits. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Rules
open Settings Tests
variable [NeZero l] {P : Params} {A : Layout P.M n N k l}
  {D : Settings} {U : Rules} {L H : ℕ} {R : U.Plan D.w L H}

structure ScopeFamily (A : Layout P.M n N k l) (U : Rules) (D : Settings) where
  plain : Environment A.core P.atom n U.r U.b D.R
  probe (s : ℝ) (x : Distances n N k) :
    Environment (installed A s x) P.atom n U.r U.b D.R
  pre : U.η ≤ D.δ/(2*N)
  post : U.η ≤ Tests.post P k N l D.δ

namespace ScopeFamily
variable {F : ScopeFamily A U D}

structure Choices (F : ScopeFamily A U D) (R : U.Plan D.w L H) where
  core (b : ℕ) (s : ℝ) : F.plain.Resolver R
  live (b : ℕ) (s : ℝ) (p : State n N k) (j : ℕ) :
    (F.probe s (D.grid P s p)).Resolver R

lemma choices (F : ScopeFamily A U D) (R : U.Plan D.w L H) (v : U.Valid D) :
    Nonempty (F.Choices R) :=
  ⟨⟨fun _ _ => Classical.choice (F.plain.resolves R v),
    fun _ _ _ _ => Classical.choice (Environment.resolves _ _ v)⟩⟩

variable [NeZero n]

def policy (good : D.Good A) (v : U.Valid D) (C : F.Choices R) : D.Policy A where
  reduce b s := F.plain.update (C.core b s) s
  check b s p j := (F.probe s (D.grid P s p)).update (C.live b s p j)
    ((Restore.route p s D.m).time D.m j)
  plain b s hs hu := F.plain.reduces v (NeZero.pos n) good.mesh.width good.grid
    ((half_le_self D.pos.le).trans hs) hu good.reg F.pre (C.core b s)
  probe b s p hs hu c _ _ j hj := by
    have a := Restore.fits c (half_pos D.pos)
      (div_le_div_of_nonneg_right hs (by norm_num)) hu good.mesh.steps
    have d := a.range j hj.le
    exact (F.probe s (D.grid P s p)).reduces v (NeZero.pos n) good.mesh.width good.grid
      d.1 d.2 good.reg F.post (C.live b s p j)

variable [NeZero N] [NeZero k]

theorem paid (good : D.Good A) (v : U.Valid D) (C : F.Choices R) :
    total (policy good v C) < 6 :=
  good.normalized _

theorem wire_length (good : D.Good A) (v : U.Valid D) (C : F.Choices R)
    (reserve : ℕ) (wires padding extra : ℝ)
    (ledger : wires+padding ≤ total (policy good v C) * ((n:ℝ)*D.w) +
      2*P.M*reserve + extra) :
    wires+padding ≤ 10*((n:ℝ)*D.w) + 2*P.M*reserve + extra :=
  good.length _ _ _ _ _ ledger

end ScopeFamily
end Rules

end AtgCheck.TagRoute
