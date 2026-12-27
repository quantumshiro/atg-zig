import AtgCheck.TagRouteReserve

/-! Restoration at rate z/s. A uniform Bregman margin pays for the old probe padding, every rounding error and a fixed net drop. The same old list is used throughout. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Restore
variable [Fintype I] {q : I → Atom} {m w H g j L : ℕ} {σ f : ℝ}
  {p y : Ledger I} {x z u : I → ℝ}

def allowance (q : I → Atom) (n w : ℕ) (s f ξ : ℝ) (p : Ledger I) :=
  Box.dual q n s (p.load w)/2-f-ξ

def result (q : I → Atom) (n m w H L : ℕ) (s f : ℝ)
    (P : ℕ → Ledger I → Prop) (step : ℕ → ℕ → Ledger I → Ledger I)
    (p : Ledger I) : Ledger I :=
  (route p s m).execute q n m w H L P step (hold p f m)

lemma rate (hs : 0 < s) (hx : Family.Box q x)
    (margin : f+ξ ≤ s/2*Family.divergence q n x (p.proposal q w s)) :
    innerN n ((route p s m).rate w) x - (route p s m).slope*Family.value q n x ≤
      allowance q n w s f ξ p := by
  have a := Box.optimal q (n:=n) (z:=p.load w) hs hx
  rw [Box.objective] at a
  rw [allowance,Phase.rate,scale_inner,route]
  simp only [Nat.cast_ofNat]
  rw [Ledger.proposal] at margin
  rw [Ledger.load] at *
  linarith only [a,margin]

lemma low (hs : 0 < s) (hf : f ≤ 1) (hξ : ξ ≤ 1) (h : 1 ≤ (H:ℝ)) (hm : 0 < m) :
    -(2*(H:ℝ)^4) ≤ 1/(m:ℝ)*(allowance q n w s f ξ p + ξ/2) := by
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),allowance]
  have b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) h) a
  linarith only [b,hf,hξ,Box.nn q (z:=p.load w) (n:=n) hs]

theorem decrease {P : ℕ → Ledger I → Prop} {step : ℕ → ℕ → Ledger I → Ledger I}
    (hp : p.capped w H) (hσ : 0 < σ) (hs : σ ≤ s/2) (unit : s ≤ 1)
    (hf : f ≤ 1) (hξ : ξ ≤ 1)
    (reg : Box.Regular q n H) (g : 0 ≤ γ) (budget : 4*(H:ℝ)^4 ≤ L*γ)
    (e : Mesh.Safe H σ (ξ/2) m w)
    (drops : ∀ j < m, Ledger.Reduces q n w H ((route p s m).time m j) γ (P j) (step j))
    (margin : ∀ j < m, ∀ y : Ledger I, y.capped w H → P j y →
      f+ξ ≤ s/2*Family.divergence q n (y.proposal q w ((route p s m).time m j))
        (p.proposal q w s)) :
    let z := result q n m w H L s f P step p
    z.capped w H ∧ z.score q n w s ≤ p.score q n w s - ξ/2 := by
  have pos : 0 < s := by linarith
  have d : Phase.Work (route p s m) q n m w H L σ γ (ξ/2)
      P step (fun _ => allowance q n w s f ξ p) := by
    refine ⟨fits hp hσ hs unit e.steps,reg,budget,g,hσ,e,drops,
      fun _ _ => low pos hf hξ reg.one e.steps,?_⟩
    intro j hj y hy pass
    have ps := (fits hp hσ hs unit e.steps).range j hj.le
    exact rate pos (Box.feasible q (hσ.trans_le ps.1) (y.nn w)) (margin j hj y hy pass)
  obtain ⟨c,b⟩ := d.result (capped (f:=f) hp e.steps)
  refine ⟨c,?_⟩
  have m' : 0 < (m:ℝ) := Nat.cast_pos.mpr e.steps
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ m'.ne',
    show (route p s m).initial + (route p s m).slope = s from add_halves s] at b
  change _ ≤ (hold p f m).score q n w (s/2)+_+_ at b
  unfold result
  conv_rhs => rw [Ledger.score]
  rw [allowance] at b
  linarith only [b,start (q:=q) (n:=n) (f:=f) (w:=w) p e.steps pos]

end Restore

end AtgCheck.TagRoute
