import AtgCheck.PlatformPanel

/-! Count the actual padding tests. The 2m+1 bits used by a report
remove that many tests from the allocated tape, even with gaps. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Panel
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {I : Type} [Fintype I] {j : b.Table I n} {x : b.Assignment j}
  {ok : b.Aligned n} {v m : ℕ} {a : Accelerator u.Input frame.Index v}
  {c : Controller frame.layout u.Input (b.controller n)} {z : ℤ}
  {r : Link.Report (fun p => Main.exponent c a p = z) m}
  {B : Type} {t : Task B frame.Index}
  (p : Panel r t x ok) (o : t.Job → Fin (T n))
  (π : Equiv.Perm frame.Index) (locality : frame.layout.Local frame.layout π)
  (jobs : Fin (T n) → List (Link.Op u.pins)) (q : Word ((h n)^2))

theorem padding :
    Fintype.card (Link.Padding (channel p o)) + (t.graph.bits+(2*m+1)) = x.length := by
  have num : Fintype.card (Set.range p.index) = t.graph.bits+(2*m+1) := by
    rw [Fintype.card_range]
    simp only [Fintype.card_sum,Fintype.card_fin,r.width,Fintype.card_empty,Nat.add_zero]
  have short := Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => i ∈ Set.range p.index))
  change Fintype.card {i // i ∉ Set.range p.index} + _ = _
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  change x.length - Fintype.card (Set.range p.index) + _ = _
  rw [←num]
  apply Nat.sub_add_cancel
  exact num.le.trans (by
    have h : Fintype.card (Set.range p.index) ≤ Fintype.card (Fin x.length) := short
    rwa [num,Fintype.card_fin] at h)

theorem total :
    (∑ i, ((fields p o π locality q).schedule jobs i).length) + t.graph.bits + m =
      x.length + 1 + ∑ i, (jobs i).length := by
  rw [count p o π locality jobs q]
  have := padding p o
  omega

theorem charge (small : ∑ i, (jobs i).length ≤ 1) (i : Fin (T n)) :
    412*((fields p o π locality q).schedule jobs i).length ≤ 412*(x.length+2) := by
  have h := total p o π locality jobs q
  have le := single_le_sum (f:=fun i => ((fields p o π locality q).schedule jobs i).length)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

end AtgCheck.Feedback.Bridge.Dispatch.Panel
