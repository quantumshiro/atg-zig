import AtgCheck.ZigTensorSplitRules

/-! General countdown proof for source while loops with a
descending physical cursor. The invariant describes both halves
of a logical list. Each step moves exactly one site from the
unprocessed prefix to the processed suffix. -/
namespace AtgCheck.Zig.Dense
variable {A S V : Type} {fuel : ℕ} {u t z : List A}

theorem reverse_steps (cond : S → Result Bool) (body : Action S V)
    (state : List A → List A → S)
    (test : ∀ u t, cond (state u t) = .ok (decide (u.length ≠ 0)))
    (next : ∀ u a t, z = u ++ a::t →
      body (state (u ++ [a]) t) = Run.pure (state u (a::t)))
    (decomp : z = u ++ t) (budget : u.length ≤ fuel) :
    Run.repeatWhile cond body Run.pure fuel (state u t) = Run.pure (state [] z) := by
  induction u using List.reverseRecOn generalizing t fuel with
  | nil =>
    rw [List.nil_append] at decomp
    subst z
    apply Run.repeatWhile_false
    exact test _ _
  | append_singleton u a ih =>
    rw [List.append_assoc,List.singleton_append] at decomp
    have yes : cond (state (u ++ [a]) t) = .ok true := by rw [test]; simp
    rw [List.length_append,List.length_singleton] at budget
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Run.repeatWhile_true _ _ _ yes,next u a t decomp,Run.step_next,Run.bind_next]
      exact ih decomp (by omega)

theorem reverse_loop (cond : S → Result Bool) (body : Action S V)
    (state : List A → List A → S)
    (test : ∀ u t, cond (state u t) = .ok (decide (u.length ≠ 0)))
    (next : ∀ u a t, z = u ++ a::t →
      body (state (u ++ [a]) t) = Run.pure (state u (a::t)))
    (budget : z.length ≤ fuel) :
    Run.repeatWhile cond body Run.pure fuel (state z []) = Run.pure (state [] z) :=
  reverse_steps cond body state test next (List.append_nil z).symm budget

end AtgCheck.Zig.Dense
