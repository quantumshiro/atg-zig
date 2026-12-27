import AtgCheck.TagRouteDrift

/-! A uniform decrease per local round, after every histogram choice, including the signed catalyst accounting and the clipping transfer to core wires. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Pile
open Motif
variable {A : J → Scope I} [Fintype J] [Fintype I]
    {F : J → Finset X} {v : I → X} {x : I → ℝ} {s h : ℕ} {C : ℝ}

variable {U : Pile A} {w : ℕ} {q : I → Atom} {p : Ledger I} {H σ : ℝ}

variable (ok : U.Paid (p.proposal q w t) h s k C)
include ok

lemma Paid.curve (hw : 0 < w) (hσ : 0 < σ) (ts : σ ≤ t)
    (reg : Box.Regular q n H) (u : (k:ℝ) ≤ α*w) (pos : 0 ≤ α) :
    normN n (U.impulse w)^2/(4*(t*(1/H))) ≤ curvature H σ s * α^2 := by
  have d := reg.norm (by positivity) (ok.impulse hw u)
  have p := reg.positive
  refine le_trans (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nn ..) d 2)
    (show 0 < 4*(σ*(1/H)) by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ts (by positivity)) (by norm_num))) ?_
  unfold curvature
  exact le_of_eq (by field_simp)

def perform (U : Pile A) (q : I → Atom) (n w H : ℕ) (C : ℝ) (p : Ledger I) :=
  (U.gross C n w p).settle q n w H

theorem Paid.drop {H : ℕ} (hn : 0 < n) (hw : 0 < w) (hh : 0 < h)
    (hσ : 0 < σ) (ts : σ ≤ t) (unit : t ≤ 1) (reg : Box.Regular q n H)
    (density : ρ*n ≤ Fintype.card J) (positive : 0 ≤ ρ) (pos : 0 ≤ α)
    (low : α*w/2 ≤ k) (u : (k:ℝ) ≤ α*w)
    (a : s*α ≤ σ*(2*(1/(H:ℝ)))*(1/h))
    (slack : curvature H σ s * α ≤ profit ρ h/2)
    (fee : γ ≤ profit ρ h*α/2) :
    (U.perform q n w H C p).capped w H ∧
      (U.perform q n w H C p).score q n w t ≤ p.score q n w t - γ := by
  have ht := hσ.trans_le ts
  have paid := ok.available hw hh hσ ts reg u a
  have drift := ok.drift hn hw hh density low positive
  have curve := ok.curve hw hσ ts reg u pos
  have d := Box.upper q (z:=p.load w) (u:=(U.gross C n w p).load w) (n:=n)
    ht ht (one_div_pos.mpr reg.positive) reg.strong
  rw [Box.drift,Box.shift,sub_self,zero_mul,zero_smul,sub_zero,sub_zero,net paid] at d
  refine ⟨Ledger.settle_capped q n w H _,?_⟩
  rw [perform,Ledger.settle_score reg ht unit hw,Ledger.score,Ledger.score]
  change p.paid+U.cash C/((n:ℝ)*w)+_ ≤ _
  rw [Ledger.proposal] at drift
  linarith only [drift,d,curve,fee,mul_le_mul_of_nonneg_right slack pos]

end Pile

end AtgCheck.TagRoute
