import AtgCheck.ZigDenseContext
import AtgCheck.ZigStable

/-! Stack preservation for heap effects, synchronized captures
and deferred releases. Heap mutations remain visible even when
the projected local variable cannot change. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
variable {S T U V : Type} {observe : S → T}

def reading (K : Type) (observe : S → T) (z : S × Heap K) : T := observe z.1

theorem Control.accept_keeps {z : S × Heap K} (y : Outcome K A)
    {k : A → Action (S × Heap K) B}
    (hx : ∀ x, Run.Keeps (reading K observe) (z.1,y.1) (k x (z.1,y.1))) :
    Run.Keeps (reading K observe) z (Control.accept z.1 y k) := by
  unfold Control.accept
  split
  · exact hx _
  rfl

theorem Control.push_stable (v : U)
    {body : Action ((U × S) × Heap K) A}
    (ha : Run.Stable (reading K (fun y => observe y.2)) body) :
    Run.Stable (reading K observe) (Control.push v body) :=
  fun z => ha ((v,z.1),z.2)

theorem Control.cleanup_keeps {z : S × Heap K} (onlyError : Bool)
    (release : S → Effect K Unit) {x : Run (S × Heap K) A}
    (hx : Run.Keeps (reading K observe) z x) :
    Run.Keeps (reading K observe) z (Control.cleanup onlyError release x) := by
  unfold Control.cleanup
  split
  · dsimp only [Control.accept]
    split <;> exact hx
  exact hx

theorem Track.steps_stable (t : Track K A) {body : A → Action (S × Heap K) B}
    (ha : ∀ x, Run.Stable (reading K observe) (body x)) (n i : ℕ) :
    Run.Stable (reading K observe) (t.steps body n i) := by
  induction n generalizing i with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro z
    rw [steps]
    exact Run.Keeps.expect _ (fun x => (ha x z).step (ih _))

theorem Track.loop_stable (t : Result (Track K A)) {body : A → Action (S × Heap K) B}
    (ha : ∀ x, Run.Stable (reading K observe) (body x)) :
    Run.Stable (reading K observe) (Track.loop t body) := by
  intro z
  rw [loop]
  apply Run.Keeps.expect
  intro x
  cases x.count with
  | none => rfl
  | some n => exact x.steps_stable ha n 0 z

theorem Slot.get_put_other (i : Slot Γ a) (j : Slot Γ b)
    (h : i.name ≠ j.name) (s : Stack K Γ) (v : Value K b) :
    i.get (j.put s v) = i.get s := by
  induction i generalizing b with
  | here =>
    cases j with
    | here => exact (h rfl).elim
    | next => rfl
  | next i ih =>
    cases j with
    | here => rfl
    | next j => exact ih j h s.2 v

end AtgCheck.Zig.Dense
