import AtgCheck.PlatformSynthesis
import AtgCheck.PlatformReports

/-! Regression tests with no cube or price hypotheses. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open scoped Classical

example : Dyadic.residue 3 2 (-131) = 125 ∧ Dyadic.carry 3 2 (-131) = -2 := by decide

example : Nonempty (Islands.Reduction 2 (-131/8) (125/8)) := by
  have h := Dyadic.reduce 3 (by decide : 0 < 2) (-131)
  rw [show Dyadic.residue 3 2 (-131) = 125 by decide] at h
  norm_num [Dyadic.scaled] at h
  simpa only [neg_div] using h

example : ∀ i : Bool,
    Link.test (BitTask.gate (fun b : Bool => fun _ : Fin 1 => b) (· = true)
      (fun _ => 0)) (fun _ => i) = if i then 1 else 0 := by
  have ok : BitTask.Determines (fun b : Bool => fun _ : Fin 1 => b)
      (· = true) (fun _ => 0) := by
    intro i j h
    have e : i = j := congrFun h 0
    rw [e]
  intro i
  have h := (BitTask.gate_iff _ _ _).mp ok i
  exact h.trans (by congr 1)

/-- A predicate depending on a fourth pin cannot always be observed
by a single table, even with arbitrary choices and repeated indices. -/
example (p : Fin 3 → Fin 4) :
    ¬ BitTask.Determines (id : Word 4 → Word 4) (fun x => ∀ i, x i = false) p := by
  intro read
  have missing : ¬Function.Surjective p := fun h => by
    have le := Fintype.card_le_of_surjective _ h
    simp at le
  unfold Function.Surjective at missing
  push Not at missing
  obtain ⟨j,hj⟩ := missing
  let x : Word 4 := fun _ => false
  let y := Function.update x j true
  have same : id x ∘ p = id y ∘ p :=
    funext fun i => by simp [y,hj i]
  have bad := (read x y same).mp (fun _ => rfl) j
  simp [y] at bad

/-- Even a conjunction of several checks cannot discriminate two
reports with identical observations. -/
example : ¬ ∃ f : Bool → Word 3 → Prop,
    ∀ x : Bool, (∀ r, f r (fun _ => false)) ↔ x = true := by
  rw [←Link.Projection.possible (fun x : Bool => x = true)
    (fun _ : Bool => fun _ => fun _ => false)]
  intro h
  obtain ⟨_,bad⟩ := h false (by decide)
  exact bad true rfl rfl

/-- An absent exponent accepts no packet, including the idle word. -/
example : ∃ d : Link.Report (fun _ : Fin 7 => False) 3,
    ∀ w, ∃ r, ¬Link.Projection.row (fun w => ∃ i, False ∧ w = d.send i)
      (fun z w => w ∘ d.scan.terminal z) r (w ∘ d.scan.terminal r) := by
  obtain ⟨d⟩ := Link.Report.compile (m:=3) (fun _ : Fin 7 => False) (by decide)
  refine ⟨d,fun w => ?_⟩
  by_contra! h
  exact ((Link.Projection.exact _ _ d.separates w).mp h).choose_spec.1

/-- Two distinct matching pairs survive. The third is rejected even
though every pair has its own well-formed encoding. -/
example : ∃ d : Link.Report (fun i : Fin 3 => i.val < 2) 2,
    Fintype.card d.scan.Bit = 5 ∧ Fintype.card (Option d.scan.Row) = 4 ∧
    d.send 0 ≠ d.send 1 ∧
    ∀ i, (∀ r, Link.Projection.row (fun w => ∃ j : Fin 3, j.val < 2 ∧ w = d.send j)
      (fun z w => w ∘ d.scan.terminal z) r (d.send i ∘ d.scan.terminal r)) ↔ i.val < 2 := by
  obtain ⟨d⟩ := Link.Report.compile (m:=2) (fun i : Fin 3 => i.val < 2) (by decide)
  refine ⟨d,d.width,by rw [Fintype.card_option,d.count],d.send.injective.ne (by decide),?_⟩
  intro i
  apply (Link.Projection.exact _ _ d.separates (d.send i)).trans
  exact ⟨fun ⟨_,h,e⟩ => (d.send.injective e).symm ▸ h, fun h => ⟨i,h,rfl⟩⟩

end AtgCheck.Feedback.Bridge
