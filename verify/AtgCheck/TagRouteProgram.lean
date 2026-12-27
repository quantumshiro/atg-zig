import AtgCheck.TagRoutePhase

/-! Iteration of all ticks with per-tick tests and independent term choices. We expose the initial and final balances for composition. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Phase
variable {q : I → Atom} {m w H g j L : ℕ} {σ : ℝ}
  {p y : Ledger I} {z u : I → ℝ} {R : Phase I}

variable [Fintype I] {P : ℕ → Ledger I → Prop} {step : ℕ → ℕ → Ledger I → Ledger I}
  {limit : ℕ → ℝ}

def next (R : Phase I) (q : I → Atom) (n m w H L : ℕ) (P : ℕ → Ledger I → Prop)
    (step : ℕ → ℕ → Ledger I → Ledger I) (j : ℕ) :=
  Ledger.tick q n w H L (P j) (step j) (R.send m j)

def execute (R : Phase I) (q : I → Atom) (n m w H L : ℕ) (P : ℕ → Ledger I → Prop)
    (step : ℕ → ℕ → Ledger I → Ledger I) (p : Ledger I) :=
  Ledger.run (R.next q n m w H L P step) p m

structure Work (R : Phase I) (q : I → Atom) (n m w H L : ℕ) (σ γ ξ : ℝ)
    (P : ℕ → Ledger I → Prop) (step : ℕ → ℕ → Ledger I → Ledger I)
    (limit : ℕ → ℝ) : Prop where
  fits : R.Fits m w H σ
  reg : Box.Regular q n H
  fuel : 4*(H:ℝ)^4 ≤ L*γ
  drop : 0 ≤ γ
  lower : 0 < σ
  mesh : Mesh.Safe H σ ξ m w
  reduces (j : ℕ) : j < m → Ledger.Reduces q n w H (R.time m j) γ (P j) (step j)
  low (j : ℕ) : j < m → -(2*(H:ℝ)^4) ≤ 1/(m:ℝ)*(limit j+ξ)
  cost (j : ℕ) : j < m → ∀ y : Ledger I, y.capped w H → P j y →
    let x := y.proposal q w (R.time m j)
    innerN n (R.rate w) x - R.slope*Family.value q n x ≤ limit j

variable (h : Work R q n m w H L σ γ ξ P step limit)
include h

lemma Work.tick (hj : j < m) (hp : p.capped w H) :
    let y := R.next q n m w H L P step j p
    y.capped w H ∧ y.score q n w (R.time m (j+1)) ≤
      p.score q n w (R.time m j) + 1/(m:ℝ)*(limit j+ξ) := by
  have a := h.fits.range j hj.le
  have b := h.fits.range (j+1) hj
  have hs := h.lower.trans_le a.1
  have hw := h.mesh.width
  refine (h.reduces j hj).tick_bound hp h.reg hs (h.lower.trans_le b.1)
    b.2 h.drop h.fuel hw (h.fits.send hj) (h.low j hj) (fun r hr g => ?_)
  have d := h.mesh.tick h.reg hs h.lower b.1 (r.nn _) (Ledger.scaled_nn (R.send m j) w)
    (h.fits.rate hw) h.fits.steep (R.inc m j) (h.cost j hj r hr g) (R.close hw m j)
  rw [Ledger.score,Ledger.deposit_load,Ledger.score,add_assoc]
  exact add_le_add le_rfl d

theorem Work.result (hp : p.capped w H) :
    let y := R.execute q n m w H L P step p
    y.capped w H ∧ y.score q n w (R.initial+R.slope) ≤
      p.score q n w R.initial + (∑ j ∈ range m, limit j)/(m:ℝ) + ξ := by
  have g := Ledger.sum_changes (step:=R.next q n m w H L P step)
    (fun j x => x.score q n w (R.time m j)) (fun j => 1/(m:ℝ)*(limit j+ξ))
    hp (fun _ hj _ h' => h.tick hj h')
  rw [R.zero_time,R.end_time h.mesh.steps,← mul_sum,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_add,one_div,inv_mul_eq_div,inv_mul_cancel_left₀ (by
      have a := h.mesh.steps; positivity),← add_assoc] at g
  exact g

end Phase

end AtgCheck.TagRoute
