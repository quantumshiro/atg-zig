import AtgCheck.GeometricCycle
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Iterate
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.CellProof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.GridProof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Waste
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Compile
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Proof
import OAI.NumberTheory.HeckeWeil.Flats.Euc.Orientation
import OAI.NumberTheory.HeckeWeil.Flats.Diag.Close

/-! Keep the precise denominator of every discarded term of the
OpenAI accelerator. It is bounded by a common grid independently of
the stage, so the final sum needs no new denominator. -/
noncomputable section
namespace AtgCheck.Acceleration
open OAI.NumberTheory.HeckeWeil.Flats Speed Speed.Assemble
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
local instance : Laws := Laws.hwAssembled
variable {c : Scale}


lemma grid {π : c.Partition} {s : Stage c} {r : Rep s.src}
    (g : Spliced π s r) (x : Tape c) :
    Ent (-(c.fastExp:ℤ)) (g.part s.Waste x) := by
  have cap : s.dst.cap ≤ c.fastExp := by oom
  unfold Spliced.part
  apply Ent.sum
  intro i
  split
  · rename_i hw
    unfold Spliced.term
    split
    · have h := (total_exp_safe (r.issue i.1) _ hw.1).trans cap
      exact (Ent.power.mul (Ent.whole (g.product_coeff _ _ x).whole)).mono (by omega)
    exact Ent.zero
  exact Ent.zero

structure Correction (π : c.Partition) (d : Tape c → ℚ) : Prop where
  saving : Saving π (savingBits c) (savingGap c) d
  height (x) : Ent (-(c.fastExp:ℤ)) (d x)

lemma advance (limit : radixFee (radixD c.M) ≤ c.r0)
    (π : c.Partition) (s : Stage c) (box : Speed.Box s.layout s.focus)
    (r : Rep s.src) :
    ∃ (r' : Rep s.dst) (a : Tape c → ℚ), Correction π a ∧
    ∀ x, Near s.src.U (r.eval x) (r'.eval x + a x) := by
  obtain ⟨m⟩ := mid s r limit
  let g := Splice.spliced π (Substitute.cell m box)
  exact ⟨Compile.rep g,g.part s.Waste,⟨g.saving,grid g⟩,
    fun x => (Compile.rep_eval g x).symm ▸ g.near x⟩

/-- The initial product and the entire correction series at any
intermediate level, with one bit of reserve per remaining stage. -/
theorem partial_sum (limit : radixFee (radixD c.M) ≤ c.r0)
    (layout : Speed.Layout c)
    (boxes : ∀ s : Stage c, s.layout = layout → Nonempty (Speed.Box s.layout s.focus))
    (π : c.Partition) (w : c.Worker) (tag : c.Taggable w)
    (i : ℕ) (hi : i ≤ c.S) :
    ∃ (l : Level c) (r : Rep l) (d : Fin i → Tape c → ℚ), Track i l ∧
      (∀ j, Correction π (d j)) ∧
      ∀ x, Near (c.r^5*c.E + (c.S-i)) (∏ t, w (x t)) (r.eval x + ∑ j, d j x) := by
  induction i with
  | zero =>
    obtain ⟨l,t,a,b⟩ := first c
    obtain ⟨r,h⟩ := start w tag l a b
    refine ⟨l,r,fun _ _ => 0,t,Fin.elim0,fun x => ?_⟩
    rw [h,Finset.sum_const_zero,add_zero]
  | succ i ih =>
    obtain ⟨l,r,d,t,ok,h⟩ := ih (by omega)
    obtain ⟨s,rfl,e,t'⟩ := nextStage layout hi t
    obtain ⟨box⟩ := boxes s e
    obtain ⟨r',a,ha,value⟩ := advance limit π s box r
    refine ⟨_,r',Fin.cons a d,t',?_,fun x => ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ha
      | succ u => rw [Fin.cons_succ]; exact ok u
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    exact (h x).trans ((value x).add_right _) (lt_min (by omega) (by oom))

end AtgCheck.Acceleration
