import AtgCheck.Tiling

/-! One independent letter per shared label per tile. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable {b : Bundle E} {r : ℕ}

lemma spread_injective :
    Function.Injective (spread : Lines b T r → Tiles b T r) := by
  intro x y e
  funext t k j
  exact congrFun (congrFun (congrFun (congrFun e t) k) j) (Classical.ofNonempty)

variable [Fintype T] [RCLike K]

lemma spread_value (K : Type) [RCLike K] (u : Lines b T r) :
    stackY K b T r (spread u) = 1 := by
  unfold stackY
  apply Finset.prod_eq_one
  intro t _
  apply Finset.prod_eq_one
  intro k _
  change b.Y K (spread u t k) = 1
  rw [b.Y_apply,if_pos]
  exact fun _ _ _ => rfl

lemma stack_support (x : Tiles b T r) (h : stackY K b T r x ≠ 0) :
    x ∈ Set.range spread := by
  have agree (t : T) (k : Fin r) : b.Agree (x t k) := by
    by_contra bad
    apply h
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    change b.Y K (x t k) = 0
    rw [b.Y_apply,if_neg bad]
  exact ⟨fun t k j => x t k j (Classical.ofNonempty),
    funext fun t => funext fun k => funext fun j =>
      funext fun i => agree t k j _ i⟩

lemma stack_fro (K : Type) [RCLike K] (b : Bundle E) (T : Type) [Fintype T] (r : ℕ) :
    fro (stackY K b T r) ^ 2 = Fintype.card (Lines b T r) := by
  rw [fro_sq,← Fintype.sum_of_injective spread spread_injective
    (fun _ : Lines b T r => (1:ℝ)) _ ?_ ?_]
  · simp
  · intro x hx
    have zero : stackY K b T r x = 0 := by_contra fun live => hx (stack_support x live)
    simp [zero]
  intro u
  simp [spread_value]

end AtgCheck.Volume
