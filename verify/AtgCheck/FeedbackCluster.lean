import AtgCheck.FeedbackLocal

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

variable {A B F X : Type} {L : Layout F X} {s : Size} {V d l : ℕ}
variable {c : Controller L A s} {a : Accelerator A X V} {m : Main c a B}
variable {code : Word d} {side : Side m code} {j : ℤ} {task : B → X → ℝ}

/-! For a fixed public compressed setting, each factor runs only
its assigned jobs. A passing collection of local histories checks
the trace, including the values sent across tile boundaries.
The report bits can depend on the particular receipt, even when
two receipts emit identical main-graph pins. -/

structure Cluster (side : Side m code) (j : ℤ) (task : B → X → ℝ) (l : ℕ) where
  wire : Channel X l
  Factor : Type
  Job : Type
  [factors : Fintype Factor]
  [jobs : Fintype Job]
  owner : Job → Factor
  eval : Job → B → X → (wire.Free → Bool) → ℝ
  contraction : ∀ b x, task b x = ∑ r, ∏ i, eval i b x r
  report : side.Receipt → wire.Checked → Bool
  worker : Local Factor X l
  glue : ∀ x z, {t // worker.ok x z t} ≃
    {r // side.accepts j r ∧ wire.fixed x (report r) z}
  grouped : ∀ x z t u, worker.score u x z (t.val u) =
    ∏ i ∈ univ.filter (owner · = u),
      eval i (side.output (glue x z t).val.2) x (wire.data z)

attribute [instance] Cluster.factors Cluster.jobs

namespace Cluster
variable (p : Cluster side j task l)

def value (x : X) (z : Word l) := ∏ u, p.worker.value u x z

def weight (x : X) (r : side.Receipt) (w : p.wire.Free → Bool) :=
  ∏ i, p.eval i (side.output r.2) x w

theorem factor (x : X) (z : Word l) :
    p.value x z = ∑ r ∈ univ.filter (side.accepts j),
      if p.wire.fixed x (p.report r) z then p.weight x r (p.wire.data z) else 0 := by
  let good (r) := side.accepts j r ∧ p.wire.fixed x (p.report r) z
  rw [value,p.worker.expand,←sum_filter,filter_filter,
    sum_subtype _ (show ∀ r, r ∈ univ.filter good ↔ good r by simp)]
  apply Fintype.sum_equiv (p.glue x z)
  intro t
  simp only [p.grouped,weight]
  exact prod_fiberwise univ p.owner (fun i =>
    p.eval i (side.output (p.glue x z t).val.2) x (p.wire.data z))

/-- Sum over all local guesses and all packed words. The exact
exterior multiplicity follows from RAM uniqueness and the two
separate channel fields, without requiring unique pins. -/
theorem run (x : X) : ∑ z, p.value x z = m.exterior j task x := by
  simp only [p.factor]
  rw [sum_comm]
  calc
    _ = side.sum j (fun b => task b x) := by
      refine sum_congr rfl fun r _ => ?_
      rw [p.wire.select]
      exact (p.contraction _ x).symm
    _ = _ := side.exact ..

end Cluster
end AtgCheck.Feedback
