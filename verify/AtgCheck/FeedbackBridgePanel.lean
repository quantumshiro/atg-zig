import AtgCheck.FeedbackBridgeTasks

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Flatten settings and all the old pairs at their prescribed
exponent. No distinct-pin or injectivity condition on the exterior
map is used in the equality of either sum. -/
namespace Catalog
open Tasks.Panel
variable {A X B F : Type} {L : Layout F X} {s : Size} {v : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} (u : Catalog B X) (m : Main c a B)

abbrev Index (c : Controller L A s) (a : Accelerator A X v) :=
  Σ i, {p : Main.Pair c a // Main.exponent c a p = u.old i}

def panel (x : X) (i : u.Index c a) :=
  (u.jobs i.1).panel (u.shift i.1) (m.pins i.2.val) x

theorem evaluated (x : X) : (result (u.panel m x):ℝ) = (u.plan m).total x := by
  rw [result,Fintype.sum_sigma]
  push_cast
  unfold Plan.total Trim.full
  refine sum_congr rfl fun i _ => ?_
  change _ = (2:ℝ)^(u.shift i) * (u.plan m).term i x
  rw [(u.plan m).witness_sum i x,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [panel,Term.signed,Task.value]
  push_cast
  rfl

theorem paths (x : X) : number (u.panel m x) = ((u.plan m).pathCount x:ℤ) := by
  rw [number,Fintype.sum_sigma,Plan.pathCount,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = ((∑ j ∈ Main.bucket c a (u.old i), (u.jobs i).count (m.pins j) x:ℕ):ℤ)
  rw [Nat.cast_sum,sum_subtype _ (show ∀ j, j ∈ Main.bucket c a (u.old i) ↔
    Main.exponent c a j = u.old i by simp [Main.bucket])]
  exact sum_congr rfl fun j _ => (u.jobs i).unsigned _ _ _

theorem pair_bits :
    Fintype.card (u.Index c a) ≤ 2^(u.bits+(s.m+1+a.bits)) := by
  rw [Fintype.card_sigma,pow_add]
  have bound (i : u.Setting) (_ : i ∈ univ) :
      Fintype.card {p : Main.Pair c a // Main.exponent c a p = u.old i} ≤ 2^(s.m+1+a.bits) := by
    rw [Fintype.card_subtype]
    exact Main.pair_count _
  exact (sum_le_sum bound).trans (by
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ u.settings)

theorem bound (x : X) {w : ℕ} (sizes : ∀ i, (u.jobs i).graph.bits ≤ w) :
    (u.plan m).pathCount x ≤ 2^(w+(u.bits+(s.m+1+a.bits))) := by
  have width : ∀ i, (u.panel m x i).width ≤ w := fun i =>
    ((u.jobs i.1).size _ _ _).trans_le (sizes _)
  have z := path_budget (u.panel m x) width u.pair_bits
  rw [←Nat.cast_le (α:=ℤ),←path_count,u.paths] at z
  exact_mod_cast z
end Catalog

end Bridge
end AtgCheck.Feedback
