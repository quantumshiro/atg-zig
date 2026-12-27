import AtgCheck.TagRouteFuel

/-! Uniform emergency budget for a tick. We may use the fallback in any individual tick, charge it to that tick's reductions and keep following the fixed schedule. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Ledger
variable [Fintype I] {q : I → Atom} {m w H g j : ℕ}
  {p r : Ledger I} {z u : I → ℝ}

variable {P : Ledger I → Prop} {L : ℕ} {step : ℕ → Ledger I → Ledger I}
  {v : I → ℕ} {σ : ℝ}

def tick (q : I → Atom) (n w H L : ℕ) (P : Ledger I → Prop)
    (step : ℕ → Ledger I → Ledger I) (v : I → ℕ) (p : Ledger I) :=
  ((pump P step L p).deposit v).settle q n w H

lemma gross (reg : Box.Regular q n H) (hw : 0 < w)
    (hs : 0 < s) (ht : 0 < t) (hp : p.capped w H) (hv : ∀ i, v i ≤ w*H^2) :
    (p.deposit v).score q n w t ≤ p.score q n w s + 2*(H:ℝ)^4 := by
  have d := reg.direct (p.nn _) (bounded hp hw)
  have c := reg.direct (scaled_nn v w) (bounded (p:=⟨0,v⟩) hv hw)
  have e := Box.upper_bound q (n:=n) ht ((p.deposit v).nn w)
  rw [deposit_load,swap_inner,add_inner,swap_inner,swap_inner n (scaled w v)] at e
  rw [score,score]
  have y : (p.deposit v).paid = p.paid := rfl
  rw [y,deposit_load]
  linarith only [e,d,c,Box.nn q (z:=p.load w) (n:=n) hs]

theorem Reduces.tick_bound
    (h : Reduces q n w H s γ P step) (hp : p.capped w H)
    (reg : Box.Regular q n H) (hs : 0 < s) (ht : 0 < t) (unit : t ≤ 1)
    (g : 0 ≤ γ) (budget : 4*(H:ℝ)^4 ≤ L*γ) (hw : 0 < w)
    (hv : ∀ i, v i ≤ w*H^2) (low : -(2*(H:ℝ)^4) ≤ a)
    (ok : ∀ y : Ledger I, y.capped w H → P y →
      (y.deposit v).score q n w t ≤ y.score q n w s + a) :
    (tick q n w H L P step v p).capped w H ∧
      (tick q n w H L P step v p).score q n w t ≤ p.score q n w s + a := by
  refine ⟨settle_capped q n w H _,?_⟩
  rw [tick,settle_score reg ht unit hw]
  obtain ⟨c,d⟩ := h.result (L:=L) hp g
  rcases d with ⟨d,e⟩|f
  · exact (ok _ c d).trans (add_le_add e le_rfl)
  linarith only [gross reg hw hs ht c hv,budget,f,low]

lemma funding (H : ℕ) (h : 0 < γ) :
    ∀ᶠ L : ℕ in atTop, 4*(H:ℝ)^4 ≤ L*γ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(H:ℝ)^4/γ))] with L a
  exact (div_le_iff₀ h).mp a

end Ledger

end AtgCheck.TagRoute
