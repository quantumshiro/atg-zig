import AtgCheck.StageDescentIterate

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Common constants and bit budgets for all descents in Theorem 9.1.
The rate, gap and routing scale are fixed independently of the input. -/

structure Config (r : Rate) where
  A : ℕ
  w : ℕ
  b : ℕ
  C : ℕ
  c : ℕ
  inc : ℕ
  L : ℕ
  d : ℕ → ℕ
  hardware : ℕ → ℝ
  pos : 0 < w
  growth : 13 ≤ r.κ*w
  prec : C + 5000 < c
  data : Slow J (fun n => d n)
  cost : Slow N hardware

structure Rails (A n E : ℕ) : Prop where
  pos : 0 < E
  upper : E ≤ e A n
  lower : e A n ≤ 128*E

namespace Config
variable {r : Rate} (c : Config r) {n E : ℕ}

abbrev Valid (n : ℕ) := Ready c.A c.w c.b n

theorem ready : ∀ᶠ n in atTop, c.Valid n := Series.ready _ _ _ c.pos

def params (h : Rails c.A n E) (Y : ℝ) (hy : 0 ≤ Y) : Parameters where
  E := E
  base := start c.A r.a r.κ n Y
  A := c.inc
  C := c.C
  c := c.c
  d := c.d n
  pos := h.pos
  floor := h.upper.trans (start_low r.pos.le hy)
  precision := c.prec

def limits (u n E : ℕ) : Limits :=
  ⟨E,e c.A n * H u n,c.d n+(n+1), c.L*(n+1)^2⟩

theorem slow (j : ℕ) : Slow J (fun n => ((c.d n+(n+1)+j:ℕ):ℝ)) := by
  have h : Slow J (fun n => (n:ℝ)) := hslow.le (Eventually.of_forall fun n =>
    ⟨Nat.cast_nonneg _,by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le⟩)
  simpa using (c.data.add (h.add (Slow.const J 1))).add (Slow.const J j)

theorem denom :
    ∃ u : ℕ, ∀ᶠ n in atTop, ∀ (h : c.Valid n) (E : ℕ) (rails : Rails c.A n E)
      (Y : ℝ) (hy : 0 ≤ Y), Y ≤ Rate.startCap c.A n →
        (c.params rails Y hy).bits h.schedule.J ≤ e c.A n * H u n := by
  obtain ⟨u,hu⟩ := exists_nat_gt ((c.A:ℝ)+3*r.κ)
  let d : ℝ := c.C + 2 + 2*(c.inc:ℝ)
  refine ⟨u,?_⟩
  filter_upwards [(hp_top (sub_pos.mpr hu)).eventually
    (eventually_ge_atTop (2048+d*32768))] with n hn
  intro h E rails Y hy cap
  have f := polynomial h r.first.le r.pos.le c.growth hy cap
    (le_refl h.schedule.J)
  let W := budget c.A r.a r.κ n Y h.schedule.J
  change 2048*E+(c.C+2+2*c.inc)*W ≤ e c.A n * H u n
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have hp1 : 1 ≤ hp (c.A+3*r.κ) n := hp_unit (by have := r.pos; positivity)
  have z : (E:ℝ) ≤ (e c.A n:ℝ)*hp (c.A+3*r.κ) n := by
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg (e c.A n)) hp1)
    exact_mod_cast rails.upper
  have hd : 0 ≤ d := by unfold d; positivity
  have hz := mul_le_mul_of_nonneg_left f hd
  have hz' := mul_le_mul_of_nonneg_right hn ((Nat.cast_nonneg _).trans z)
  rw [← hp_nat, show hp u n = hp (c.A+3*r.κ) n * hp (u-(c.A+3*r.κ)) n by
    rw [← hp_add,show ((c.A:ℝ)+3*r.κ)+(u-(c.A+3*r.κ)) = u by ring]]
  change 2048*(E:ℝ)+d*budget c.A r.a r.κ n Y h.schedule.J ≤ _
  nlinarith only [hz,hz',z]

end Config
end Series
end AtgCheck.StageDescent
