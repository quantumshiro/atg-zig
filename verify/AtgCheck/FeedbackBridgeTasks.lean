import AtgCheck.FeedbackBridgeArchive

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Public settings of the second compression do not mention any
controller, selector or particular graph input. Each carries an
actual §10 task graph. Its unsigned contribution counts the
nonzero assignments of the shared messages. -/
open AtgCheck.IslandRam

structure Task (B X : Type) where
  graph : Graph
  external : B → X → graph.X → Bool
  negative : Bool

namespace Task
variable {B X : Type} (t : Task B X)

def atPins (b : B) (x : X) := inputOf t.graph (t.external b x)
def panel (j : ℤ) (b : B) (x : X) : Tasks.Panel.Term Unit :=
  ⟨fun _ => t.atPins b x,t.negative,j⟩

def sign : ℤ := if t.negative then -1 else 1
def integer (b : B) (x : X) := t.sign * (t.atPins b x).signed
def count (b : B) (x : X) := (t.atPins b x).paths.toNat

theorem value (j : ℤ) (b : B) (x : X) :
    (t.panel j b x).integer = t.integer b x := by
  change t.sign * (∏ _ : Unit, (t.atPins b x).signed) = _
  simp [integer]

theorem unsigned (j : ℤ) (b : B) (x : X) :
    (t.panel j b x).population = (t.count b x:ℤ) := by
  simp [Tasks.Panel.Term.population,panel,count,Int.toNat_of_nonneg (t.atPins b x).nonneg]

theorem size (j : ℤ) (b : B) (x : X) :
    (t.panel j b x).width = t.graph.bits := by
  simp [Tasks.Panel.Term.width,panel,atPins,inputOf]

theorem grid (b : B) (x : X) : Grid 2 0 (t.integer b x:ℝ) := ⟨t.integer b x,by simp⟩

theorem cost (b : B) (x : X) : ‖(t.integer b x:ℝ)‖ ≤ t.count b x := by
  have le : |t.integer b x| ≤ (t.count b x:ℤ) := by
    rw [←t.unsigned 0 b x,←t.value 0 b x,Tasks.Panel.Term.flatten,Tasks.Panel.Term.expand]
    exact abs_sum_le_sum_abs _ _
  rw [Real.norm_eq_abs]
  exact_mod_cast le

end Task

structure Catalog (B X : Type) where
  Setting : Type
  [finite : Fintype Setting]
  bits : ℕ
  code : Setting ↪ Word bits
  old : Setting → ℤ
  shift : Setting → ℤ
  jobs : Setting → Task B X

attribute [instance] Catalog.finite
namespace Catalog
variable {A X B F : Type} {L : Layout F X} {s : Size} {v : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} (u : Catalog B X)

def plan (m : Main c a B) : Plan m where
  Setting := u.Setting
  bits := u.bits
  code := u.code
  old := u.old
  shift := u.shift
  task i b x := (u.jobs i).integer b x
  unsigned i := (u.jobs i).count
  integral i := (u.jobs i).grid
  paths i := (u.jobs i).cost

theorem settings : Fintype.card u.Setting ≤ 2^u.bits :=
  (Fintype.card_le_of_injective _ u.code.injective).trans_eq (words _)

end Catalog

end Bridge
end AtgCheck.Feedback
