import AtgCheck.ZigDenseStable

/-! A lexical write-set check for deferred cleanup. Local captures
cannot obscure an assignment to an outer variable. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

namespace Code

def targets : {Γ : Env} → Code r Γ → List String
  | _, .done | _, .again | _, .leave | _, .ret _ | _, .tail _ | _, .err _ => []
  | _, .decl _ _ _ _ k | _, .bind _ _ _ k => k.targets
  | _, .assign i _ k | _, .update _ i _ k | _, .poisonM i k | _, .poisonT i k =>
    i.name::k.targets
  | _, .write _ k | _, .cleanup _ _ k => k.targets
  | _, .guard _ _ b k | _, .loop _ b k | _, .each _ _ _ b k
  | _, .zip _ _ _ _ _ b k | _, .triple _ _ _ _ _ _ _ b k => b.targets ++ k.targets
  | _, .branch _ b d k => b.targets ++ d.targets ++ k.targets

theorem frame (p fuel : ℕ) (f : Links K) (c : Code r Γ)
    (i : Slot Γ a) (h : i.name ∉ c.targets) :
    Run.Stable (reading K i.get) (c.exec p fuel f) := by
  induction c with
  | done | err | leave | again => exact fun _ => rfl
  | ret =>
    intro s
    rw [exec]
    exact Run.Keeps.expect _ (fun _ => rfl)
  | tail =>
    intro s
    rw [exec]
    apply Control.accept_keeps
    exact fun _ => rfl
  | decl _ _ _ _ _ ih =>
    intro s
    rw [exec]
    apply Run.Keeps.expect
    intro x
    exact Control.push_stable x (ih i.next h) s
  | bind _ _ _ _ ih =>
    intro s
    rw [exec]
    apply Control.accept_keeps
    intro x
    exact Control.push_stable x (ih i.next h) _
  | assign j _ _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.expect
    intro x
    exact (ih i h.2 _).start (i.get_put_other j h.1 s.1 x)
  | update _ j _ _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.expect
    intro _
    apply Run.Keeps.expect
    intro x
    exact (ih i h.2 _).start (i.get_put_other j h.1 s.1 x)
  | poisonM j _ ih | poisonT j _ ih =>
    simp only [targets,List.mem_cons,not_or] at h
    intro s
    rw [exec]
    exact (ih i h.2 _).start (i.get_put_other j h.1 s.1 none)
  | write _ _ ih =>
    intro s
    rw [exec]
    apply Control.accept_keeps
    exact fun _ => ih i h _
  | cleanup _ _ _ ih =>
    intro s
    rw [exec]
    exact Control.cleanup_keeps _ _ (ih i h s)
  | guard _ _ _ _ ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.expect
    intro b
    cases b with
    | false => exact ik i h.2 s
    | true => exact (ib i h.1 s).bind (ik i h.2)
  | branch _ _ _ _ ib id' ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.expect
    intro b
    apply Run.Keeps.bind _ (ik i h.2)
    cases b with
    | false => exact id' i h.1.2 s
    | true => exact ib i h.1.1 s
  | loop _ _ _ ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    exact (Run.Stable.loop (inc := Run.pure) _ fuel (ib i h.1) (fun _ => rfl) s).bind (ik i h.2)
  | each _ _ _ _ _ ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.bind _ (ik i h.2)
    apply Track.loop_stable
    exact fun x => Control.push_stable x (ib i.next h.1)
  | zip _ _ _ _ _ _ _ ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.bind _ (ik i h.2)
    apply Track.loop_stable
    exact fun x => Control.push_stable x.2 (Control.push_stable x.1 (ib i.next.next h.1))
  | triple _ _ _ _ _ _ _ _ _ ib ik =>
    simp only [targets,List.mem_append,not_or] at h
    intro s
    rw [exec]
    apply Run.Keeps.bind _ (ik i h.2)
    apply Track.loop_stable
    exact fun x => Control.push_stable x.2.2 (Control.push_stable x.2.1
      (Control.push_stable x.1 (ib i.next.next.next h.1)))

end Code
end AtgCheck.Zig.Dense
