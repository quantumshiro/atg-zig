import AtgCheck.RelaxSizes

/-! Termination, a bound for every update schedule, and existence of the
same final group sizes found by the local checks. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}
namespace Network
variable {N : Network V} {r : ℕ} {a : V → ℝ} {x : ℝ} {b c : V → ℕ}

inductive Trace (N : Network V) : (V → ℕ) → (V → ℕ) → ℕ → Prop
  | empty (b : V → ℕ) : Trace N b b 0
  | cons {u v w : V → ℕ} {n} (h : N.Step u v) (t : Trace N v w n) : Trace N u w (n+1)

variable [Fintype V]

theorem increases (h : N.Step b c) : (∑ v, b v) < ∑ v, c v := by
  obtain ⟨h,w,hw⟩ := move h
  exact sum_lt_sum (fun v _ => h v) ⟨w,mem_univ _,hw⟩

theorem limit {n} (hx : 0≤x) (s : N.State r x a b) (t : N.Trace b c n) :
    n + (∑ v, b v) ≤ Fintype.card V*r ∧ N.State r x a c := by
  induction t with
  | empty =>
    simpa using And.intro (sum_le_sum (s:=univ) (fun v _ => s.cap v)) s
  | cons h _ ih =>
    obtain ⟨e,f⟩ := ih (preserve hx s h)
    have := increases h
    exact ⟨by omega,f⟩

theorem terminates {b : V → ℕ} (hx : 0≤x) (s : N.State r x a b) :
    ∃ c n, N.Trace b c n ∧ n + (∑ v, b v) ≤ Fintype.card V*r ∧ N.Feasible r x a c ∧ N.Tight x a c := by
  by_cases h : ∃ c, N.Step b c
  · obtain ⟨c,hc⟩ := h
    obtain ⟨d,n,t,_,e⟩ := terminates (b:=c) hx (preserve hx s hc)
    exact ⟨d,n+1,.cons hc t,(limit hx s (.cons hc t)).1,e⟩
  · exact ⟨b,0,.empty b,(limit hx s (.empty b)).1,stable s h⟩
termination_by Fintype.card V*r - ∑ v, b v
decreasing_by
  have u := increases hc
  have k := (limit hx s (.cons hc (.empty c))).1
  omega

theorem exists_sizes (N : Network V) (hx : 0≤x) (p : ∀ v, a v ≤ 2^r*x) :
    ∃! c, N.Feasible r x a c ∧ N.Tight x a c := by
  obtain ⟨u,hu⟩ := initial p
  obtain ⟨c,_,_,_,h,t⟩ := terminates hx (start_state (N:=N) hu)
  exact ⟨c,⟨h,t⟩,fun _ e => unique hx e.1 e.2 h t⟩

end Network
end AtgCheck.Repack
