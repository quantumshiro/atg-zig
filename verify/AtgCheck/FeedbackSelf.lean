import AtgCheck.FeedbackExecute

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Advice is fixed before the controller is selected. A fixed
program operates on an independent read-only copy. Only the final
substitution sets the two program strings equal. -/

variable {A X B F : Type} {L : Layout F X} {s : Size} {V d : ℕ}
variable {a : Accelerator A X V}

structure System (L : Layout F X) (s : Size) (a : Accelerator A X V)
    (B : Type) (d : ℕ) where
  Advice : Type
  advice : Advice
  run : Advice → Word d → Word d → Controller L A s
  main : ∀ u, Main (run advice u u) a B
  plan : ∀ u, Plan (main u)

namespace System
variable (f : System L s a B d)

def controller (u : Word d) := f.run f.advice u u

/-- The implementation statement for a fixed program with a variable
read-only source. The variable source enters the side trace through
Side.load. This premise refers only to execution at fixed input pins. -/
def Implements (code : Word d) (v : A → X → ℝ) (I : X → ℝ) :=
  ∀ u, Execution (f.run f.advice code u) (f.plan u) u v I

theorem self {code : Word d} {v : A → X → ℝ} {I : X → ℝ} (h : f.Implements code v I) :
    (f.controller code).Z v = I + (f.plan code).reduced := (h code).identity_sum

end System

variable {p : StageDescent.Price X} {B₀ : ℕ} {δ : ℝ} {z t u I : X → ℝ}

/-- Subtract (15.2) from (15.1), keeping 18E low bits after adding
the two errors and preserving the dyadic correction grid. -/
theorem recover (h : Cheap p s B₀ δ z t)
    (k : ∀ x, Close (20*s.E) (19*s.E) (u x) (t x)) (eq : z = I+u) :
    ∃ C, p C ((2-δ/2)*s.E) ∧ (∀ x, Grid 2 (-((B₀+100*s.E:ℕ):ℤ)) (C x)) ∧
      ∀ x, Close (20*s.E) (18*s.E) (I x) (C x) := by
  obtain ⟨C,G,L,e,pay,hc,hg,hl⟩ := h
  refine ⟨C,pay,hc,fun x => ?_⟩
  have first : Close (20*s.E) (18*s.E+1) (I x) (t x + C x - u x) := by
    have pos := s.pos
    refine Close.weaken (q:=100*s.E) ⟨G x, (hg x).weaken AtgCheck.Rail.radix
      (by omega),?_⟩ le_rfl (by omega)
    have r := congrFun e x
    rw [eq] at r
    simp only [Pi.sub_apply,Pi.add_apply] at r
    rw [show I x - (t x + C x-u x) - G x = L x by linarith only [r]]
    exact hl x
  obtain ⟨a,ha,le⟩ := (k x).symm.weaken le_rfl
    (show 18*s.E+1 ≤ 19*s.E by have := s.pos; omega)
  refine first.triangle ⟨a,ha,?_⟩
  rwa [show t x + C x-u x-C x-a = t x-u x-a by ring]

end AtgCheck.Feedback
