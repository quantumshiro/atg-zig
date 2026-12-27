import AtgCheck.ZigDenseOutcome

/-! A reusable induction principle for for-loop execution. The
invariant is indexed by the number of completed iterations. Each
fetch uses the current heap. A body can advance, continue or stop
with a specified error. The whole loop cannot leak a continue. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}

inductive Progress {S A : Type} (allowContinue : Bool)
    (post : S → Prop) (failure : S → Stop → Prop) : Run S A → Prop
  | next {s} : post s → Progress allowContinue post failure (Run.pure s)
  | again {s} : allowContinue = true → post s → Progress allowContinue post failure (s,.again)
  | halt {s e} : failure s e → Progress allowContinue post failure (s,.halt e)

namespace Progress
variable {S : Type} {again : Bool} {post post' : S → Prop} {err err' : S → Stop → Prop}
  {out : Run S A}

theorem map (hx : Progress again post err out) (hs : ∀ s, post s → post' s)
    (he : ∀ s e, err s e → err' s e) : Progress again post' err' out := by
  cases hx with
  | next h => exact .next (hs _ h)
  | again g h => exact .again g (hs _ h)
  | halt h => exact .halt (he _ _ h)

theorem step (hx : Progress false post err out) : Progress true post err out := by
  cases hx with
  | next h => exact .next h
  | again g _ => contradiction
  | halt h => exact Progress.halt h

theorem total (hx : Progress false post (fun _ _ => False) out) :
    ∃ y, out = Run.pure y ∧ post y := by
  cases hx with
  | next h => exact ⟨_,rfl,h⟩
  | again g _ => contradiction
  | halt h => exact False.elim h

end Progress

namespace Track
variable {S : Type} {tr : Track K A} {body : A → Action (S × Heap K) B}
  {z : S × Heap K} {P : ℕ → S × Heap K → Prop} {E : S × Heap K → Stop → Prop}

theorem invariant (tr : Track K A) (body : A → Action (S × Heap K) B)
    (P : ℕ → S × Heap K → Prop) (E : S × Heap K → Stop → Prop)
    (initial : P i z) (bound : i+n = m)
    (advance : ∀ j, j < m → ∀ y, P j y →
      ∃ x, tr.fetch j y.2 = .ok x ∧ Progress true (P (j+1)) E (body x y)) :
    Progress false (P m) E (tr.steps body n i z) := by
  induction n generalizing i z with
  | zero =>
    rw [steps]
    exact .next (by simpa only [← bound,Nat.add_zero] using initial)
  | succ n ih =>
    obtain ⟨x,get,hx⟩ := advance i (by omega) z initial
    rw [steps,get,Run.expect_ok]
    generalize body x z = r at hx ⊢
    cases hx with
    | next h =>
      rw [Run.step_next]
      exact ih h (by omega)
    | again _ h => exact ih h (by omega)
    | halt h => exact Progress.halt h

theorem loop_invariant (ht : tr.count = some m) (initial : P 0 z)
    (advance : ∀ j, j < m → ∀ y, P j y →
      ∃ x, tr.fetch j y.2 = .ok x ∧ Progress true (P (j+1)) E (body x y)) :
    Progress false (P m) E (loop (.ok tr) body z) := by
  rw [loop_eq ht]
  exact invariant tr body P E initial (Nat.zero_add _) advance

end Track

abbrev Stable {S : Type} (again : Bool) (s : S) (post : Heap K → Prop)
    (failure : Heap K → Stop → Prop) (x : Run (S × Heap K) A) :=
  Progress again (fun z => z.1 = s ∧ post z.2) (fun z e => z.1 = s ∧ failure z.2 e) x

namespace Stable
variable {S : Type} {s : S} {again : Bool} {post : Heap K → Prop}
  {failure : Heap K → Stop → Prop} {out : Run (S × Heap K) A} {e : Stop}

theorem next (hp : post h) : Stable (A := A) again s post failure (Run.pure (s,h)) :=
  Progress.next ⟨rfl,hp⟩

theorem skip (hp : post h) : Stable (A := A) true s post failure ((s,h),.again) :=
  .again rfl ⟨rfl,hp⟩

theorem halt (hf : failure h e) : Stable (A := A) again s post failure ((s,h),.halt e) :=
  Progress.halt ⟨rfl,hf⟩

theorem total (hx : Stable false s post (fun _ _ => False) out) :
    ∃ g, out = Run.pure (s,g) ∧ post g := by
  cases hx with
  | again g _ => contradiction
  | @next z h =>
    rcases z with ⟨t,g⟩
    rcases h with ⟨(rfl : t = s),hp⟩
    exact ⟨g,rfl,hp⟩
  | halt h => exact False.elim h.2

theorem bind {post' : Heap K → Prop} {k : Action (S × Heap K) A}
    (hx : Stable false s post failure out)
    (hk : ∀ g, post g → Stable again s post' failure (k (s,g))) :
    Stable again s post' failure (Run.bind out k) := by
  cases hx with
  | again g _ => contradiction
  | @next z h =>
    rcases z with ⟨t,g⟩
    rcases h with ⟨(rfl : t = s),hp⟩
    exact hk _ hp
  | halt h => exact Progress.halt h

theorem loop (tr : Track K A) (body : A → Action (S × Heap K) B)
    (P : ℕ → Heap K → Prop) (E : Heap K → Stop → Prop)
    (ht : tr.count = some m) (initial : P 0 h)
    (advance : ∀ j, j < m → ∀ g, P j g →
      ∃ x, tr.fetch j g = .ok x ∧ Stable true s (P (j+1)) E (body x (s,g))) :
    Stable false s (P m) E (Track.loop (.ok tr) body (s,h)) := by
  refine Track.loop_invariant (P := fun i z => z.1 = s ∧ P i z.2)
    (E := fun z e => z.1 = s ∧ E z.2 e) ht ⟨rfl,initial⟩ ?_
  rintro j hj ⟨t,g⟩ ⟨(rfl : t = s),hp⟩
  exact advance j hj g hp

end Stable
end AtgCheck.Zig.Dense
