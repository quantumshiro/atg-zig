import AtgCheck.PlatformLoopPlan
import AtgCheck.PlatformSample

/-! Compile a retained table before reading the source or loading the
firmware. The blank script fixes the labels, shifts and port addresses. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {b : Budget} {D : ℕ → ℕ} {n : ℕ} {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (p : Plan b D n) (y : Display u.Input frame.Index (V n) (D n))

def stub : Script (binary y p.adm) where
  room := (Nat.add_le_add_right p.header _).trans p.win.branch
  identity := blank u
  work _ := output u p.assignment p.win.alignment (Equiv.refl _) (fun _ _ _ h => h)

variable (k : (binary y p.adm).Kept (b.E n))

def cluster : Panel ((stub p y).checker (fun _ => false) ((binary y p.adm).old k.val))
    ((binary y p.adm).jobs k.val) p.assignment p.win.alignment :=
  (panel _ _ _ _ (by
    rw [p.size]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Socket.enough b D n)
    change 0+(2*((4*h n+2+(4*h n+2))+1+y.a.bits+1)+1) ≤ _
    have := y.short
    unfold Socket.rows
    omega)).some

def owner (_ : ((binary y p.adm).jobs k.val).Job) := (p.cluster y k).owner

variable {y} (s : Sample (D:=D) y)

def work := Link.Distribute.worker (p.owner y k) (BitTask.gates (s.op p.adm k))

def code : Fin (T n) → List (Link.Op u.pins) :=
  ((p.cluster y k).fields (p.owner y k) (Equiv.refl _) (fun _ _ _ h => h)
    (fun _ => false)).schedule (p.work k s)

theorem pay (i : Fin (T n)) : 412*((p.code k s) i).length ≤ cost n (Socket.span b D n) := by
  have one : ∑ j, (p.work k s j).length ≤ 1 := by
    unfold work
    erw [Link.Distribute.count]
    change (∑ j : Option Unit, (BitTask.gates (s.op p.adm k) j).length) ≤ 1
    simp [Fintype.sum_option,BitTask.gates]
  exact (Panel.charge (p.cluster y k) (p.owner y k) (Equiv.refl _) (fun _ _ _ h => h)
    (p.work k s) (fun _ => false) one i).trans_eq (by rw [p.size]; rfl)

def loadFor : Load u := p.load u (p.code k s) (p.pay k s)

def choice : (p.loadFor k s).Choice := ⟨p.assignment,fits p.win p.caps _ p.own⟩

theorem program : (p.loadFor k s).ops (p.choice k s).val = p.code k s := by
  change (if p.assignment.owner = Prod.fst then p.code k s else fun _ => []) = _
  rw [if_pos p.own]

end AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
