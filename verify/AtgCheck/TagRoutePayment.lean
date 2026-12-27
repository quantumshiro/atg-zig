import AtgCheck.TagRouteDepot

/-! Physical accounting through both outer phases, including the initial core padding, emergency ticks and all skipped iterations. -/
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

namespace Depot
variable [Fintype Z] [NeZero n] (K : Depot F Z) (h : D.Good A)
  (v : U.Valid D) (tree : (U.r:ℝ)*U.b ≤ U.C) (o : F.Choices R)

local notation "T" => Rules.ScopeFamily.policy h v o

def totalFlow (b : ℕ) (Y : Phase (Item n N k)) (ts : ∀ j < D.m, D.stop ≤ Y.time D.m j)
    (p : State n N k) :
    Post Z P P.atom n D.w U p (Settings.execute T b Y p)
      (∑ j ∈ range D.m, Y.send D.m j) (D.m*(D.L*(1+D.m*D.L))) :=
  Post.phase (NeZero.pos n) h.mesh.width Y (fun j => D.cheap P (Y.time D.m j))
    (fun j => act T (b*D.m+j) (Y.time D.m j))
    (fun j a => K.actPost h v tree o (b*D.m+j) (ts j a)) D.L D.H p

def book : Post Z P P.atom n D.w U (⟨0,0⟩ : State n N k)
    (run T) D.input.source D.steps := by
  let a := K.totalFlow h v tree o 0 D.input
    (fun j _ => by rw [input_time];exact D.unit) (start P n N k)
  let b := K.totalFlow h v tree o 1 D.cooling
    (fun j a => (D.when_bound a.le).1) (Settings.execute T 0 D.input (start P n N k))
  have d : (∑ j ∈ range D.m, D.input.send D.m j) =
      (D.input (n:=n) (N:=N) (k:=k)).source := by
    ext i
    rw [Finset.sum_apply,input_exact D h.mesh.steps]
  have e : (∑ j ∈ range D.m, (D.cooling (n:=n) (N:=N) (k:=k)).send D.m j) = 0 := by
    ext i
    rw [Finset.sum_apply]
    simpa [cooling,Phase.send] using Mesh.release (0:ℕ) h.mesh.steps
  have f : D.m*(D.L*(1+D.m*D.L))+D.m*(D.L*(1+D.m*D.L)) = D.steps := by
    rw [steps]
    ring
  have initial : Post Z P P.atom n D.w U (⟨0,0⟩ : State n N k)
      (start P n N k) 0 0 := by
    simpa only [Ledger.pay,zero_add,start] using (Post.install (U:=U) (P:=P)
      (q:=P.atom) (Z:=Z) (w:=D.w)
      (NeZero.pos n) (quota n N k) (⟨0,0⟩ : State n N k))
  simpa only [d,e,f,zero_add,add_zero,Settings.run] using initial.join (a.join b)

end Depot
end Traffic

end AtgCheck.TagRoute
