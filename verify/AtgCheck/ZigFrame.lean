import AtgCheck.ZigStable

/-! A syntactic frame rule. If the name of a slot never appears as
the target of an update, every terminating or interrupted execution
leaves that slot intact. This is used to lower element captures in
for loops to index-based writes. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}
open Run

theorem Ref.read_set_other {u : Ty} (i : Ref Γ t) (j : Ref Γ u)
    (h : i.name ≠ j.name) (s : Store Γ) (v : Val u) :
    i.read (j.set s v) = i.read s := by
  induction i generalizing u with
  | here =>
    cases j with
    | here => exact (h rfl).elim
    | next => rfl
  | next i ih =>
    cases j with
    | here => rfl
    | next j => exact ih j h s.2 v

def Cmd.targets : {Γ : Ctx} → Cmd r Γ → List String
  | _, .done | _, .ret _ | _, .err _ | _, .leave | _, .again => []
  | _, .decl _ _ _ _ k => k.targets
  | _, .assign i _ k => i.name::k.targets
  | _, .update i _ _ k => i.name::k.targets
  | _, .put i _ _ k => i.name::k.targets
  | _, .mark i _ _ k => i.name::k.targets
  | _, .invoke _ k => k.targets
  | _, .guard _ b k => b.targets ++ k.targets
  | _, .each _ _ b k => b.targets ++ k.targets
  | _, .zip _ _ _ _ b k => b.targets ++ k.targets
  | _, .indexed _ _ _ b k => b.targets ++ k.targets
  | _, .range _ _ _ b k => b.targets ++ k.targets
  | _, .loop _ j b k => j.targets ++ b.targets ++ k.targets
  | _, .allocWords _ _ _ _ k => k.targets
  | _, .allocFlags _ _ _ _ k => k.targets

theorem Cmd.frame (p fuel : ℕ) (f : Imports) (c : Cmd r Γ)
    (i : Ref Γ t) (h : i.name ∉ c.targets) : Stable i.read (c.exec p fuel f) := by
  induction c with
  | done | err | leave | again => exact fun _ => rfl
  | ret =>
    intro s
    rw [exec]
    exact Keeps.expect _ (fun _ => rfl)
  | decl _ _ _ _ _ ih =>
    intro s
    rw [exec]
    apply Keeps.expect
    intro a
    exact Keeps.enter a (ih i.next h)
  | assign j _ _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro a
    exact (ih i h.2 _).start (i.read_set_other j h.1 s a)
  | update j _ _ _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro a
    apply Keeps.expect
    intro b
    exact (ih i h.2 _).start (i.read_set_other j h.1 s b)
  | put j _ _ _ ih | mark j _ _ _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro a
    apply Keeps.expect
    intro b
    apply Keeps.expect
    intro v
    exact (ih i h.2 _).start (i.read_set_other j h.1 s v)
  | invoke _ _ ih =>
    intro s
    rw [exec]
    exact Keeps.expect _ (fun _ => ih i h s)
  | guard _ _ _ ih ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro b
    cases b with
    | false => exact ik i h.2 s
    | true => exact (ih i h.1 s).bind (ik i h.2)
  | each _ _ _ _ ih ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro xs
    apply Keeps.bind
    · exact Stable.each xs (read := i.read) (ih i.next h.1) s
    exact ik i h.2
  | zip _ _ _ _ _ _ ih ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro xs
    apply Keeps.expect
    intro ys
    split
    · apply Keeps.bind
      · exact Stable.zip xs ys (read := i.read) (ih i.next.next h.1) s
      exact ik i h.2
    rfl
  | indexed _ _ _ _ _ ih ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro xs
    apply Keeps.bind
    · exact Stable.indexed xs 0 (read := i.read) (ih i.next.next h.1) s
    exact ik i h.2
  | range _ _ _ _ _ ih ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.expect
    intro l
    apply Keeps.expect
    intro u
    split
    · apply Keeps.bind
      · exact Stable.each _ (read := i.read) (ih i.next h.1) s
      exact ik i h.2
    rfl
  | loop _ _ _ _ ij ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Keeps.bind
    · exact Stable.loop _ fuel (ib i h.1.2) (ij i h.1.1) s
    exact ik i h.2
  | allocWords _ _ _ _ _ ih | allocFlags _ _ _ _ _ ih =>
    intro s
    rw [exec]
    apply Keeps.expect
    intro n
    split
    · apply Keeps.expect
      intro a
      exact Keeps.enter _ (ih i.next h)
    rfl

end AtgCheck.Zig
