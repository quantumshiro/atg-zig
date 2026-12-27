import AtgCheck.PlatformReadout

/-! Compile the report predicate from the projections of valid words.
A rejected word needs one projection that no valid word shares.
This is also necessary for any conjunction on the specified probes. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Link
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Projection
variable {X R : Type} (ok : X → Prop) (see : R → X → Word 3)

def row (r : R) (v : Word 3) := ∃ x, ok x ∧ see r x = v

def Separates := ∀ x, ¬ok x → ∃ r, ∀ y, ok y → see r y ≠ see r x

theorem exact (h : Separates ok see) (x) :
    (∀ r, row ok see r (see r x)) ↔ ok x := by
  refine ⟨fun all => ?_,fun hx _ => ⟨x,hx,rfl⟩⟩
  by_contra bad
  obtain ⟨r,reject⟩ := h x bad
  obtain ⟨y,yes,same⟩ := all r
  exact reject y yes same

theorem possible : Separates ok see ↔
    ∃ f : R → Word 3 → Prop, ∀ x, (∀ r, f r (see r x)) ↔ ok x := by
  refine ⟨fun h => ⟨row ok see,exact ok see h⟩,?_⟩
  rintro ⟨f,proof⟩ x no
  obtain ⟨r,bad⟩ := not_forall.mp (mt (proof x).mp no)
  exact ⟨r,fun y hy eq => bad (eq ▸ (proof y).mpr hy r)⟩
end Projection

variable {A B X F : Type} {L : Layout F X} {s : Size} {l n v k : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {t : Task B X}
  {u : Link c a t l n} {j : ℤ} {pins : View X (Word k) n l} {R : Type}

def validReport (u : Link c a t l n) (j : ℤ) (w : u.wire.Checked → Bool) :=
  ∃ p, Main.exponent c a p = j ∧ w = u.send p

structure Addresses (u : Link c a t l n) (j : ℤ) (pins : View X (Word k) n l) (R : Type) where
  worker : R → Fin n
  probe : R → Fin 3 → Fin k
  source : R → Fin 3 → u.wire.Checked
  mapped : ∀ r x z, pins (worker r) x z ∘ probe r = u.wire.reports z ∘ source r
  distinguish : Projection.Separates (validReport u j) (fun r w => w ∘ source r)
  mover : u.wire.pack.Moved → Fin n
  left : u.wire.pack.Moved → Fin k
  right : u.wire.pack.Moved → Fin k
  sent : ∀ i x z, pins (mover i) x z (left i) = z (u.wire.pack.atBit (.inr i))
  received : ∀ i x z, pins (mover i) x z (right i) = u.wire.pack.read x i
  padder : Padding u → Fin n
  address : Padding u → Fin k
  padding : ∀ i x z, pins (padder i) x z (address i) = z i.val

namespace Addresses
variable (d : Addresses u j pins R)

def fields : u.Fields j pins R where
  rule r w := Projection.row (validReport u j) (fun i w => w ∘ d.source i) r (w ∘ d.source r)
  report := Projection.exact _ _ d.distinguish
  verify r := by
    apply BitTask.check _ (d.worker r) (d.probe r)
    rintro ⟨x,z⟩ ⟨x',z'⟩ eq
    simp only [Function.uncurry,d.mapped] at eq ⊢
    rw [eq]
  move i := Readable.copy (d.mover i) (d.left i) (d.right i) (d.sent i) (d.received i)
  pad i := Readable.zero (d.padder i) (d.address i) (d.padding i)

end Addresses
end AtgCheck.Feedback.Bridge.Link
