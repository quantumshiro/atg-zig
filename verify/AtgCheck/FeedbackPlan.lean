import AtgCheck.FeedbackTrim

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! A compressed setting contains only the public data
(j₀, ξ, τ). The witness of the side computation is still an old
selector and an independent accelerator descriptor. -/

variable {A X B F : Type} {L : Layout F X} {s : Size} {V : ℕ}
variable {c : Controller L A s} {a : Accelerator A X V} {m : Main c a B}

structure Plan (m : Main c a B) where
  Setting : Type
  [finite : Fintype Setting]
  bits : ℕ
  code : Setting ↪ Word bits
  old : Setting → ℤ
  shift : Setting → ℤ
  task : Setting → B → X → ℝ
  integral : ∀ v b x, Grid 2 0 (task v b x)
  unsigned : Setting → B → X → ℕ
  paths : ∀ v b x, ‖task v b x‖ ≤ unsigned v b x

attribute [instance] Plan.finite

namespace Plan
variable (p : Plan m)

abbrev Witness (v : p.Setting) := {i // Main.exponent c a i = p.old v}
abbrev Kept := {v : p.Setting // Trim.keep s.E (p.shift v)}

def term (v : p.Setting) := m.exterior (p.old v) (p.task v)

def total (x : X) := Trim.full p.shift (fun v => p.term v x)
def reduced (x : X) := Trim.short s.E p.shift (fun v => p.term v x)

def pathCount (x : X) :=
  ∑ v, ∑ i ∈ Main.bucket c a (p.old v), p.unsigned v (m.pins i) x

theorem witness_sum (v : p.Setting) (x : X) :
    p.term v x = ∑ i : p.Witness v, p.task v (m.pins i.val) x := by
  exact sum_subtype _ (fun i => by simp [Main.bucket]) _

theorem retained (x : X) :
    p.reduced x = ∑ v : p.Kept, (2:ℝ)^(p.shift v.val) * p.term v.val x := by
  exact sum_subtype _ (fun i => by simp) _

theorem term_integral (v : p.Setting) (x : X) : Grid 2 0 (p.term v x) :=
  Grid.sum fun _ _ => p.integral ..

theorem path_bound (x : X) : ∑ v, ‖p.term v x‖ ≤ p.pathCount x := by
  unfold pathCount
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro v _
  rw [Nat.cast_sum]
  exact norm_sum_le_of_le _ fun i _ => p.paths v (m.pins i) x

/-- Precisely the two numerical hypotheses used from the second
compression, before pruning by exponent. -/
structure Compression (p : Plan m) : Prop where
  room : 100*s.E + V^3 ≤ V^4
  near : ∀ x, Close (20*s.E) (20*s.E)
    (∑ j ∈ Finset.Icc (-((V:ℤ)^4)) ((V:ℤ)^4), (2:ℝ)^j * m.exterior j m.graph x) (p.total x)
  count : ∀ x, p.pathCount x ≤ 2^(9*s.E)

/-- Equation (15.2) for any controller, using its original public settings. -/
theorem compressed (h : p.Compression) (x : X) :
    Close (20*s.E) (19*s.E) (p.reduced x) (c.Z a.value x) := by
  rw [m.full h.room]
  exact Trim.compare s.pos (fun v => p.term_integral v x)
    ((p.path_bound x).trans (by exact_mod_cast h.count x)) (h.near x)

theorem exponent (v : p.Kept) : |p.shift v.val| ≤ (100*s.E:ℤ) := by
  have ⟨l,u⟩ := v.property
  exact abs_le.mpr (by omega)

end Plan
end AtgCheck.Feedback
