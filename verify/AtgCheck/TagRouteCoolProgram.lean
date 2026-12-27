import AtgCheck.TagRouteCooling

/-! The second outer phase and its switch to direct core routing at the rational endpoint. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

variable {p : Ledger (Item n N k)}

lemma cool_rate (D : Settings) (x : Distances n N k) :
    innerN n (D.cooling.rate D.w) x - (D.cooling (n:=n) (N:=N) (k:=k)).slope*P.f x =
      (1-D.stop)*P.f x := by
  simp [innerN,cooling,Phase.rate,Ledger.scaled]
  ring

variable [NeZero n] [NeZero N] [NeZero k]

theorem Good.cool (h : D.Good A) (T : Policy D A) (hp : p.capped D.w D.H) :
    (execute T 1 D.cooling p).capped D.w D.H ∧
    (execute T 1 D.cooling p).score P.atom n D.w D.stop ≤ p.score P.atom n D.w 1 + 2 := by
  have d : Phase.Work D.cooling P.atom n D.m D.w D.H D.L (D.stop/2) D.γ (1/2)
      (fun j => D.cheap P (D.whenAt j))
      (fun j => act T (1*D.m+j) (D.whenAt j)) (D.limit P) := by
    refine ⟨D.cooling_fits,h.reg,h.fuel,h.decrease.le,half_pos D.pos,h.outer,?_,?_,?_⟩
    · intro j hj
      exact h.reduces T _ (D.when_bound hj.le).1 (D.when_bound hj.le).2
    · intro j hj
      exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg (by positivity)
        (add_nonneg (Good.pay_nonnegative D P hj) (by norm_num)))
    intro j hj y _ a
    have e := h.excess_le (D.pos.trans_le (D.when_bound hj.le).1) a
    have b : P.f (y.proposal P.atom D.w (D.whenAt j)) - P.j (D.whenAt j) ≤ 1/2 := by
      rw [Params.excess] at e
      split at e
      · exact (max_le_iff.mp e).1
      exact e
    dsimp only
    refine (cool_rate D (P:=P) (y.proposal P.atom D.w (D.whenAt j))).le.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [b]) (sub_nonneg.mpr D.unit)
  obtain ⟨a,b⟩ := d.result hp
  refine ⟨a,?_⟩
  change (execute T 1 D.cooling p).score P.atom n D.w (1+(D.stop-1)) ≤
    p.score P.atom n D.w 1 + _ + 1/2 at b
  rw [add_sub_cancel ..] at b
  linarith only [h.total_pay,b]

end Settings

end AtgCheck.TagRoute
