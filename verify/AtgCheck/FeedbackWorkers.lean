import AtgCheck.FeedbackSide

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Equality of the diagnostic branch and the requested exterior
contraction. This calculation includes the checked relays, implicit
sum over messages and the independent positive-sign side trace. -/

variable {A X B F : Type} {L : Layout F X} {s : Size} {V d l : ℕ}
variable {c : Controller L A s} {a : Accelerator A X V} {m : Main c a B}
variable {code : Word d}

/-- Each task contributes its signed accepting count at fixed incident
bits. The local evaluations may include arbitrary internal sums. -/
structure Workers (task : B → X → ℝ) (l : ℕ) where
  pack : Pack X l
  Task : Type
  Factor : Type
  [tasks : Fintype Task]
  [factors : Fintype Factor]
  owner : Task → Factor
  eval : Task → B → X → (pack.Bit → Bool) → ℝ
  contraction : ∀ b x, task b x = ∑ w, ∏ t, eval t b x w

attribute [instance] Workers.tasks Workers.factors

namespace Workers
variable {task : B → X → ℝ} (w : Workers task l)

def grouped (b : B) (x : X) (v : w.pack.Bit → Bool) :=
  ∏ f, ∏ t ∈ univ.filter (w.owner · = f), w.eval t b x v

lemma factorization (b : B) (x : X) : ∑ v, w.grouped b x v = task b x := by
  rw [w.contraction]
  exact sum_congr rfl (fun v _ => prod_fiberwise univ w.owner (fun t => w.eval t b x v))

def signed (u : Side m code) (j : ℤ) (x : X) (z : Word l) :=
  if w.pack.legal x z then u.sum j (fun b => w.grouped b x (w.pack.fromWord z)) else 0

/-- A public compressed selector has weight one before its scalar
exponent is applied. The old selector is hidden in the side trace. -/
theorem realizes (u : Side m code) (j : ℤ) (x : X) :
    ∑ z, w.signed u j x z = m.exterior j task x := by
  rw [show (∑ z, w.signed u j x z) =
      ∑ v, u.sum j (fun b => w.grouped b x v) from
    w.pack.sum x (fun v => u.sum j (fun b => w.grouped b x v))]
  simp only [u.exact]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => w.factorization (m.pins i) x)

end Workers
end AtgCheck.Feedback
