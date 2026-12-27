import AtgCheck.PlatformReportBudget

/-! Place the first copy of a whole report on one worker.
The extension to a permutation preserves every unused tape position
as an available destination. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open scoped Classical

namespace Socket
variable {F : Type} {frame : Bundle F} {s : Size} {d t l : ℕ}
  (u : Board frame s d t) (i : Fin t) (room : l ≤ s.limit) (block : s.Q ∣ l)
  (fits : l ≤ u.bucket)

def loc (j : Fin l) := u.divide (i, Fin.castLE fits j)
def pos (room : l ≤ s.limit) (j : Fin l) : Fin (16*s.limit) := ⟨j.val,j.isLt.trans_le (room.trans (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem place : ∃ π : Equiv.Perm (Fin (16*s.limit)),
    ∀ j : Fin l, π (loc u i fits j) = pos (s:=s) room j := by
  apply Equiv.Perm.exists_extending_pair
  · intro x y h
    have e := congrArg Prod.snd (u.divide.injective h)
    exact Fin.ext (congrArg (Fin.val (n:=u.bucket)) e)
  · intro x y h
    exact Fin.ext (congrArg (Fin.val (n:=16*s.limit)) h)

def output : Output u where
  firmware := Dispatch.blank u
  length := l
  room := room
  block := block
  transfer := (place u i room fits).choose
  perm := Equiv.refl _
  stays _ _ _ h := h

def pin (j : Fin l) : Fin u.pins :=
  Fin.natAdd u.rails (Fin.natAdd d (Fin.castLE fits j))

theorem read (q x) (z : Word l) (j : Fin l) :
    (output u i room block fits).visible q i x z (pin u fits j) = z j := by
  let o := output u i room block fits
  simp only [Output.visible,Board.localPins,pin,Fin.append_right]
  change o.tape.encode z ((place u i room fits).choose (loc u i fits j)) = z j
  rw [(place u i room fits).choose_spec j]
  exact o.tape.left z j

variable {v : ℕ} {a : Accelerator u.Input frame.Index v}
  {c : Controller frame.layout u.Input s} {j : ℤ} {B : Type} {m : ℕ}
  (r : Link.Report (fun p => Main.exponent c a p = j) m) (task : Task B frame.Index)
  (short : task.graph.bits + (2*m+1) ≤ l) (owner : task.Job → Fin t)

def atRow (k : Option r.scan.Row) (p : Fin 3) : Fin l :=
  (r.channel task short owner).wire.pack.atBit (.inl (.inr (r.scan.terminal k p)))

def access (q : Word d) : Link.Report.Access r task short owner
    ((output u i room block fits).visible q) where
  owner _ := i
  pin k p := pin u fits (atRow u r task short owner k p)
  seen k x z := funext fun p => read u i room block fits q x z (atRow u r task short owner k p)
  padder _ := i
  zero h := pin u fits h.val
  pad h x z := read u i room block fits q x z h.val

end Socket
end AtgCheck.Feedback.Bridge
