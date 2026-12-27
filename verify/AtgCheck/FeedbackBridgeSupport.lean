import AtgCheck.FeedbackBridgePipeline

/-! Characterize when a local signed rule can be executed from the
selected pins alone. Inspecting single-coordinate flips suffices. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

namespace Projection
variable {k l : ℕ} (f : Word k → ℤ) (π : Fin l → Fin k)

def essential (j : Fin k) := ∃ x : Word k, f (Function.update x j (!(x j))) ≠ f x

theorem depends :
    (∀ j, essential f j → j ∈ Set.range π) ↔
      ∀ x y : Word k, x ∘ π = y ∘ π → f x = f y := by
  constructor
  · intro cover x y agree
    have drop (s : Finset (Fin k)) (u : Word k) (fixed : u ∘ π = y ∘ π)
        (outside : ∀ j ∉ s, u j = y j) : f u = f y := by
      induction s using Finset.induction_on generalizing u with
      | empty => exact congrArg f (funext (fun j => outside j (by simp)))
      | @insert j s hj ih =>
        let v := Function.update u j (y j)
        have same : f u = f v := by
          by_cases b : u j = y j
          · simp [v,←b]
          by_contra neq
          have flip : (!(u j)) = y j := by
            cases h : u j <;> cases e : y j <;> simp_all
          have ess : essential f j := ⟨u,by rw [flip];exact Ne.symm neq⟩
          obtain ⟨i,rfl⟩ := cover j ess
          exact b (congrFun fixed i)
        apply same.trans
        apply ih v
        · funext i
          by_cases e : π i = j
          · simp [v,e]
          exact (Function.update_of_ne e _ _).trans (congrFun fixed i)
        intro i hi
        by_cases e : i = j
        · simp [v,e]
        exact (Function.update_of_ne e _ _).trans (outside i (by simp [hi,e]))
    exact drop univ x agree (by simp)
  rintro h j ⟨x,hx⟩
  by_contra bad
  apply hx
  apply h
  funext i
  exact Function.update_of_ne (show π i ≠ j from fun e => bad ⟨i,e⟩) _ _

end Projection
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

namespace Decoder
variable {l n : ℕ} (r : Decoder p l n) {script : Script p}
  (a : Placement (r.boot script))

/-- If the selector and worker identify the class, no inter-worker
equality test is needed. Repeated input coordinates are allowed. -/
theorem individual (classes : Function.Injective (Function.uncurry r.group))
    (read : ∀ k i j, Projection.essential (a.charge k i) j → j ∈ Set.range (r.pins k i)) :
    r.Consistent a := by
  intro k i w k' i' w' e
  have id : (k,i) = (k',i') := classes (congrArg Prod.fst e)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj id
  exact (Projection.depends _ _).mp (read k i) w w' (congrArg Prod.snd e)

end Decoder
end AtgCheck.Feedback.Bridge
