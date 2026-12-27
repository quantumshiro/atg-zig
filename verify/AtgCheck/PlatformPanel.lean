import AtgCheck.PlatformOutlet

/-! Place checked reports on an allocated tape. The worker assignment,
the addresses, and all tests are independent of the source word.
Padding checks run at the owner of each remaining tape bit. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {I : Type} [Fintype I] {j : b.Table I n} {x : b.Assignment j}
  {ok : b.Aligned n} {v m : ℕ} {a : Accelerator u.Input frame.Index v}
  {c : Controller frame.layout u.Input (b.controller n)} {z : ℤ}
  (r : Link.Report (fun p => Main.exponent c a p = z) m)
  {B : Type} (t : Task B frame.Index)

abbrev Panel (x : b.Assignment j) (ok : b.Aligned n) :=
  Cluster u x ok ((Fin t.graph.bits ⊕ r.scan.Bit) ⊕ Empty)

theorem panel (x : b.Assignment j) (ok : b.Aligned n)
    (room : T n * (t.graph.bits + (2*m+1)) ≤ x.length) :
    Nonempty (Panel r t x ok) := by
  apply cluster
  simpa only [Fintype.card_sum,Fintype.card_fin,r.width,Fintype.card_empty,Nat.add_zero]

namespace Panel
variable {r t} (p : Panel r t x ok) (o : t.Job → Fin (T n))
  (π : Equiv.Perm frame.Index) (locality : frame.layout.Local frame.layout π)

def channel : Link c a t x.length (T n) where
  wire := {
    pack := {
      Bit := Fin t.graph.bits ⊕ r.scan.Bit
      Moved := Empty
      atBit := p.index
      read _ i := i.elim }
    Free := Fin t.graph.bits
    Checked := r.scan.Bit
    fields := Equiv.refl _ }
  layout := Equiv.refl _
  send := r.send
  owner := o

def rule (i : Option r.scan.Row) (w : Word 3) :=
  ∃ y, (∃ k, Main.exponent c a k = z ∧ y = r.send k) ∧ y ∘ r.scan.terminal i = w

def op (i : Option r.scan.Row) : Link.Op u.pins where
  pins k := contact u x ok (p.index (.inl (.inr (r.scan.terminal i k))))
  rule w := if rule (r:=r) i w then 1 else 0
  bounded _ := by split <;> norm_num

def fields (q : Word ((h n)^2)) : Link.Fields (channel p o) z
    ((output u x ok π locality).visible q) (Option r.scan.Row) where
  rule i w := rule (r:=r) i (w ∘ r.scan.terminal i)
  report := Link.Projection.exact _ _ r.separates
  move i := Empty.elim i
  pad i := Link.Readable.zero (outlet u x ok i.val).1 (contact u x ok i.val)
    (fun a w => read u x ok π locality q a w i.val)
  verify i := {
    worker := p.owner
    check := op p i
    eval a w := by
      have eq : (output u x ok π locality).visible q p.owner a w ∘ (op p i).pins =
          (channel p o).wire.reports w ∘ r.scan.terminal i := by
        funext k
        let h := Sum.inl (β:=Empty) (Sum.inr (α:=Fin t.graph.bits) (r.scan.terminal i k))
        rw [←p.same h]
        exact read u x ok π locality q a w (p.index h)
      rw [Link.test,eq]
      rfl }

variable (jobs : Fin (T n) → List (Link.Op u.pins))

theorem shared (q q' : Word ((h n)^2)) :
    (fields p o π locality q).schedule jobs = (fields p o π locality q').schedule jobs := by
  have same : ∀ i, ((fields p o π locality q).route i).worker =
      ((fields p o π locality q').route i).worker := by
    rintro (e|i|r)
    · exact Empty.elim e
    · rfl
    · rfl
  have ops : ∀ i, ((fields p o π locality q).route i).check =
      ((fields p o π locality q').route i).check := by
    rintro (e|i|r)
    · exact Empty.elim e
    · rfl
    · rfl
  funext i
  simp only [Link.Fields.schedule,Link.Readable.checks,Link.Readable.owned,same,ops]

theorem count (q : Word ((h n)^2)) :
    ∑ i, ((fields p o π locality q).schedule jobs i).length =
      Fintype.card (Link.Padding (channel p o)) + (m+2) + ∑ i, (jobs i).length := by
  refine (Link.Fields.count (fields p o π locality q) jobs).trans ?_
  rw [Fintype.card_option,r.count]
  have zero : Fintype.card (channel p o).wire.pack.Moved = 0 := Fintype.card_eq_zero (α:=Empty)
  rw [zero,Nat.zero_add]

end Panel
end AtgCheck.Feedback.Bridge.Dispatch
