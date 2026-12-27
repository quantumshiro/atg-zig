import AtgCheck.ChainBank

/-! Finite branching compositions. Stopping a term on either side
uses its current exponent. A subsequent substitution affects only the
branches that actually enter that step. -/
noncomputable section
namespace AtgCheck.Chain
open Finset Tasks Tasks.Panel Fusion
open scoped Classical

inductive Run : ℤ → ℤ → Output → Prop
  | finish (e : ℤ) (keep : Bool) (b : Block) :
      Run e b.signed (Output.terminal keep e b)
  | place {I J V D H : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype D] [Fintype H]
      [DecidableEq I] [DecidableEq J]
      {p : Repack.Pad I J} {r : Relay p} {s : Lift.Schedule V D H}
      (a : Lift.Placement r s) {e : ℤ} {x : Output}
      (rest : Run e (∑ y, a.target y) x) : Run e (∑ y, a.source y) x
  | extend {I J K W : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W]
      (order : I ⊕ K ≃ J) (before : W → I → ℤ) (after : W → J → ℤ)
      (real : ∀ w i, after w (order (.inl i)) = before w i)
      (empty : ∀ w k, after w (order (.inr k)) = 1)
      {e : ℤ} {x : Output} (rest : Run e (∑ w, ∏ j, after w j) x) :
      Run e (∑ w, ∏ i, before w i) x
  | compact {I J K W : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W]
      (order : I ⊕ K ≃ J) (before : W → J → ℤ) (after : W → I → ℤ)
      (real : ∀ w i, before w (order (.inl i)) = after w i)
      (empty : ∀ w k, before w (order (.inr k)) = 1)
      {e : ℤ} {x : Output} (rest : Run e (∑ w, ∏ i, after w i) x) :
      Run e (∑ w, ∏ j, before w j) x
  | shared {I O V R : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype R]
      (c : I → Cell) (old : R → O → End c → End c → ℤ)
      {W L : Choice c → Type} [∀ h, Fintype (W h)] [∀ h, Fintype (L h)]
      (p : R → ∀ h, V → Position (W h)) (w : ∀ r h, Wiring c (old r) h (p r h))
      (index : ∀ r h, L h ≃ Levels (p r h))
      (level : ∀ h, L h → ℕ) (same : ∀ r h l, weight (p r h) (index r h l) = level h l)
      (base : ℤ) (x : (Σ h, L h) → Output)
      (rest : ∀ h l, Run (base + shift c h + level h l)
        (∑ r, output (p r h) (index r h l)) (x ⟨h,l⟩)) :
      Run base (∑ r, ∑ z, product c (old r) z z) (Output.merge x)
  | replace {I O V : Type} [Fintype I] [Fintype O] [Fintype V]
      (c : I → Cell) (old : O → End c → End c → ℤ)
      {W : Choice c → Type} [∀ h, Fintype (W h)]
      (p : ∀ h, V → Position (W h)) (w : ∀ h, Wiring c old h (p h))
      (base : ℤ) (x : (Σ h, Levels (p h)) → Output)
      (rest : ∀ h l, Run (base + shift c h + weight (p h) l) (output (p h) l) (x ⟨h,l⟩)) :
      Run base (∑ z, product c old z z) (Output.merge x)

namespace Run
variable {e z : ℤ} {x : Output}

theorem correct (a : Run e z x) : x.value = (2:ℚ)^e * (z:ℚ) := by
  induction a with
  | finish => exact Output.stop ..
  | place d _ ih => rw [ih,d.preserved.1]
  | extend order before after real empty _ ih =>
    rw [ih]
    congr 2
    refine sum_congr rfl fun w _ => ?_
    rw [← order.prod_comp (after w),Fintype.prod_sum_type]
    simp only [real,empty,prod_const_one,mul_one]
  | compact order before after real empty _ ih =>
    rw [ih]
    congr 2
    refine sum_congr rfl fun w _ => ?_
    rw [← order.prod_comp (before w),Fintype.prod_sum_type]
    simp only [real,empty,prod_const_one,mul_one]
  | shared c old p w index level same base x _ ih =>
    rw [Output.total,Fintype.sum_sigma,Int.cast_sum,mul_sum]
    conv_lhs =>
      simp only [ih,Int.cast_sum,mul_sum]
      arg 2; ext h; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [routed c (old r) (p r) (w r) base]
    refine sum_congr rfl fun h _ => ?_
    rw [← (index r h).sum_comp]
    simp only [same]
  | replace c old p w base x _ ih =>
    rw [Output.total,Fintype.sum_sigma,routed c old p w base]
    exact sum_congr rfl fun h _ => sum_congr rfl fun l _ => ih h l

theorem execute (a : Run e z x) :
    x.kept.cpu.signed + x.discarded.cpu.signed = (2:ℚ)^e * (z:ℚ) ∧
    (x.kept.cpu.support.card:ℤ) = ∑ i, (x.kept.program i).paths ∧
    (x.discarded.cpu.support.card:ℤ) = ∑ i, (x.discarded.program i).paths :=
  ⟨x.execute.trans a.correct,x.kept.realize.2,x.discarded.realize.2⟩

end Run
end AtgCheck.Chain
