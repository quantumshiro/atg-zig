import AtgCheck.ZigAlignment

/-! Frame lemmas for the command evaluator. A projection that is
preserved by the actions remains invariant across early returns,
break and continue, traps, failed allocation and exhaustion of fuel. -/
namespace AtgCheck.Zig.Run
variable {S A B T α β : Type}

def Keeps (read : S → T) (s : S) (x : Run S α) : Prop := read x.1 = read s
def Stable (read : S → T) (act : Action S α) : Prop := ∀ s, Keeps read s (act s)

namespace Keeps
variable {read : S → T} {s t : S} {x : Run S α}

theorem pure (read : S → T) (s : S) : Keeps (α := α) read s (Run.pure s) := rfl
theorem same (read : S → T) (s : S) (o : Flow α) : Keeps read s (s,o) := rfl

theorem start (h : Keeps read t x) (e : read t = read s) : Keeps read s x :=
  h.trans e

theorem expect (v : Result β) {k : β → Run S α} (h : ∀ a, Keeps read s (k a)) :
    Keeps read s (Run.expect s v k) := by
  cases v with
  | error => rfl
  | ok => exact h _

theorem bind (h : Keeps read s x) {k : Action S α} (hk : Stable read k) :
    Keeps read s (Run.bind x k) := by
  unfold Run.bind
  cases x.2 <;> first | exact h | exact (hk _).start h

theorem step (h : Keeps read s x) {k : Action S α} (hk : Stable read k) :
    Keeps read s (Run.step x k) := by
  unfold Run.step
  cases x.2 <;> first | exact h | exact (hk _).start h

theorem enter (a : A) {k : Action (A × S) α} (h : Stable (fun y => read y.2) k) :
    Keeps read s (Run.enter s a k) := h (a,s)

end Keeps

namespace Stable
variable {read : S → T}

theorem each (xs : List A) {body : Action (A × S) α}
    (h : Stable (fun s => read s.2) body) : Stable read (Run.each body xs) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons a xs ih =>
    intro s
    rw [Run.each]
    exact (Keeps.enter a h).step ih

theorem indexed (xs : List A) (j : ℕ) {body : Action (A × ℕ × S) α}
    (h : Stable (fun s => read s.2.2) body) : Stable read (Run.indexed body xs j) := by
  induction xs generalizing j with
  | nil => exact fun _ => rfl
  | cons a xs ih =>
    intro s
    rw [Run.indexed]
    apply Keeps.step
    · exact h (a,j,s)
    exact ih _

theorem zip (xs : List A) (ys : List B) {body : Action (A × B × S) α}
    (h : Stable (fun s => read s.2.2) body) : Stable read (Run.zip body xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact fun _ => rfl
  | cons a xs ih =>
    cases ys with
    | nil => exact fun _ => rfl
    | cons b ys =>
      intro s
      rw [Run.zip]
      apply Keeps.step
      · exact h (a,b,s)
      exact ih _

theorem loop (cond : S → Result Bool) {body inc : Action S α} (fuel : ℕ)
    (hb : Stable read body) (hi : Stable read inc) :
    Stable read (repeatWhile cond body inc fuel) := by
  induction fuel with
  | zero =>
    intro s
    rw [repeatWhile]
    exact Keeps.expect _ (by intro a; cases a <;> rfl)
  | succ n ih =>
    intro s
    rw [repeatWhile]
    apply Keeps.expect
    intro a
    cases a with
    | false => rfl
    | true => exact (hb s).step (fun y => (hi y).bind ih)

end Stable
end AtgCheck.Zig.Run
