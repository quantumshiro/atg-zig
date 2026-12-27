import AtgCheck.FeedbackBridgeJobs
import AtgCheck.FeedbackBridgeSide

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The checked fields distinguish canonical old pairs. An
implementation may include extra deterministic fields from the
trace for local tests. Only the accepted pair has to be recoverable.
The free fields belong entirely to the task graph. -/
variable {A B F X : Type} {L : Layout F X} {s : Size} {d l v n : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {m : Main c a B} {q : Word d}

structure Link (c : Controller L A s) (a : Accelerator A X v) (t : Task B X)
    (l n : ℕ) where
  wire : Channel X l
  layout : wire.Free ≃ Fin t.graph.bits
  send : Main.Pair c a ↪ (wire.Checked → Bool)
  owner : t.Job → Fin n

namespace Link
variable {t : Task B X} (u : Link c a t l n)

abbrev Pair := Main.Pair c a
def report (side : Side m q) (r : side.Receipt) := u.send r.1
def Good (j : ℤ) (x : X) (z : Word l) (p : Main.Pair c a) :=
  Main.exponent c a p = j ∧ u.wire.fixed x (u.send p) z

theorem unique {j : ℤ} {x : X} {z : Word l} {p p' : Main.Pair c a}
    (hp : u.Good j x z p) (hp' : u.Good j x z p') : p = p' :=
  u.send.injective (hp.2.2.symm.trans hp'.2.2)

def exact (side : Side m q) (j : ℤ) (x : X) (z : Word l) :
    {p // u.Good j x z p} ≃
      {r // side.accepts j r ∧ u.wire.fixed x (u.report side r) z} where
  toFun p := ⟨(p.1,(side.ram q p.1).record),⟨p.2.1,(side.ram q p.1).complete⟩,p.2.2⟩
  invFun r := ⟨r.1.1,r.2.1.1,r.2.2⟩
  left_inv _ := rfl
  right_inv r := Subtype.ext (Prod.ext rfl ((side.ram q r.1.1).sound r.2.1.2).symm)

def packet (m : Main c a B) (i : Fin n) (x : X) (z : Word l) (p : Main.Pair c a) :=
  t.packet u.owner i (m.pins p) x (t.layout u.layout (u.wire.data z))

theorem unit (m : Main c a B) (i : Fin n) (x : X) (z : Word l) (p : Main.Pair c a) :
    |u.packet m i x z p| ≤ 1 := t.unit ..

def splitCode (m : ℕ) : Code m ↪ Word (m+1) :=
  (Function.Embedding.nonempty_of_card_le (by rw [words,←codes]; omega)).some

def encode (c : Controller L A s) (a : Accelerator A X v) :
    Main.Pair c a ↪ Word (s.m+1+a.bits) where
  toFun p := Fin.append (splitCode _ (c.code p.1)) (a.code p.2)
  inj' := by
    intro i j h
    refine Prod.ext (c.code.injective ((splitCode _).injective ?_)) (a.code.injective ?_)
    · ext k
      simpa using congrFun h (Fin.castAdd a.bits k)
    ext k
    simpa using congrFun h (Fin.natAdd (s.m+1) k)

/-- Consecutive fields suffice when the channel carries the old
pair only. Arbitrary placements may add checked trace traffic. -/
def direct (c : Controller L A s) (a : Accelerator A X v) (t : Task B X)
    (h : t.graph.bits+(s.m+1+a.bits) ≤ l) (o : t.Job → Fin n) :
    Link c a t l n where
  wire := {
    pack := {
      Bit := Fin t.graph.bits ⊕ Fin (s.m+1+a.bits)
      Moved := Empty
      atBit := (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
      read _ e := e.elim }
    Free := Fin t.graph.bits
    Checked := Fin (s.m+1+a.bits)
    fields := Equiv.refl _ }
  layout := Equiv.refl _
  send := encode c a
  owner := o

end Link

end Bridge
end AtgCheck.Feedback
