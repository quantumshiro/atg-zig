import AtgCheck.CertifiedSpeed

/-! Retain the complete sequence of signed block circuits. In particular,
the input of the next grid is the compiled output of this grid. -/
noncomputable section
namespace AtgCheck.Acceleration
open OAI.NumberTheory.HeckeWeil.Flats Speed Speed.Assemble
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
local instance : Laws := Laws.hwAssembled
variable {c : Scale}

/-- A single layout and worker are fixed for the whole trace. Discards
are recorded newest first, including the actual spliced grid. -/
inductive Trace (layout : Speed.Layout c) (π : c.Partition) (w : c.Worker) :
    ∀ (i : ℕ) {l : Level c}, Rep l → (Fin i → Tape c → ℚ) → Type 1
  | initial {l : Level c} (r : Rep l) (track : Track 0 l)
      (top : l.d = c.h) (single : l.t = 1)
      (exact : ∀ x, r.eval x = ∏ t, w (x t)) :
      Trace layout π w 0 r (fun _ _ => 0)
  | step {i : ℕ} (s : Stage c) (same : s.layout = layout)
      (track : Track (i+1) s.dst) (r : Rep s.src) (d : Fin i → Tape c → ℚ)
      (prev : Trace layout π w i r d) (grid : Spliced π s r) :
      Trace layout π w (i+1) (Compile.rep grid) (Fin.cons (grid.part s.Waste) d)

variable {layout : Speed.Layout c} {π : c.Partition} {w : c.Worker}
  {i : ℕ} {l : Level c} {r : Rep l} {d : Fin i → Tape c → ℚ}

theorem Trace.correct (t : Trace layout π w i r d) (hi : i ≤ c.S) :
    Track i l ∧ (∀ j, Correction π (d j)) ∧
    ∀ x, Near (c.r^5*c.E + (c.S-i)) (∏ a, w (x a)) (r.eval x + ∑ j, d j x) := by
  induction t with
  | initial _ track _ _ h =>
    refine ⟨track,Fin.elim0,fun x => ?_⟩
    rw [h,Finset.sum_const_zero,add_zero]
  | step s _ track _ _ _ g ih =>
    obtain ⟨_,ok,near⟩ := ih (by omega)
    refine ⟨track,?_,fun x => ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨g.saving,grid g⟩
      | succ j => rw [Fin.cons_succ]; exact ok j
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc, Compile.rep_eval]
    exact (near x).trans ((g.near x).add_right _) (lt_min (by omega) (by oom))

structure Builder (c : Scale) where
  layout : Speed.Layout c
  limit : radixFee (radixD c.M) ≤ c.r0
  box : ∀ s : Stage c, s.layout = layout → Speed.Box s.layout s.focus

namespace Builder
variable (b : Builder c)

def next (π : c.Partition) (s : Stage c) (e : s.layout = b.layout) (r : Rep s.src) :
    Spliced π s r :=
  Splice.spliced π (Substitute.cell (mid s r b.limit).some (b.box s e))

theorem build (π : c.Partition) (w : c.Worker) (tag : c.Taggable w)
    (i : ℕ) (hi : i ≤ c.S) :
    ∃ (l : Level c) (r : Rep l) (d : Fin i → Tape c → ℚ),
      Nonempty (Trace b.layout π w i r d) := by
  induction i with
  | zero =>
    obtain ⟨l,t,a,h⟩ := first c
    obtain ⟨r,v⟩ := start w tag l a h
    exact ⟨l,r,_,⟨.initial r t a h v⟩⟩
  | succ i ih =>
    obtain ⟨l,r,d,⟨prev⟩⟩ := ih (by omega)
    obtain ⟨s,rfl,e,t⟩ := nextStage b.layout hi (prev.correct (by omega)).1
    exact ⟨_,_,_,⟨.step s e t r d prev (b.next π s e r)⟩⟩

end Builder

structure Stream (b : Builder c) (π : c.Partition) (w : c.Worker) where
  level : Level c
  result : Rep level
  waste : Fin c.S → Tape c → ℚ
  history : Trace b.layout π w c.S result waste

def Builder.stream (b : Builder c) (π : c.Partition) (w : c.Worker) (tag : c.Taggable w) :
    Stream b π w := Classical.choice (by
  obtain ⟨l,r,d,⟨t⟩⟩ := b.build π w tag _ le_rfl
  exact ⟨⟨l,r,d,t⟩⟩)

namespace Stream
variable {b : Builder c} (s : Stream b π w)

def fast := End.fast s.result (last (s.history.correct le_rfl).1)
def correction (x : Tape c) := ∑ j, s.waste j x

theorem near (x : Tape c) :
    Near (c.r^5*c.E) (∏ a, w (x a)) (s.fast.eval x + s.correction x) := by
  rw [fast,End.exact_eval]
  exact ((s.history.correct le_rfl).2.2 x).mono (by omega)

theorem price : Saving π (c.E * c.s ^ ⌜400⌝) c.speedSave s.correction :=
  Saving.sum (fun j => ((s.history.correct le_rfl).2.1 j).saving) (by oom) (by oom)

theorem height (x : Tape c) : Ent (-(c.fastExp:ℤ)) (s.correction x) :=
  Ent.sum (fun j => ((s.history.correct le_rfl).2.1 j).height x)

end Stream

theorem builders {k g : ℕ} (hk : 2 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k (fun c => Nonempty (Builder c)) := by
  have boxes := Speed.Box.boxAPI.boxes k hk (Mesh.missing_iff.mpr ⟨g,gap⟩)
  refine ((large k).and boxes).mono ?_
  rintro c _ ⟨limit,layout,all⟩
  refine ⟨layout,limit,fun s e => Classical.choice ?_⟩
  exact e.symm ▸ all s.focus

end AtgCheck.Acceleration
