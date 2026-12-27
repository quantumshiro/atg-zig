import AtgCheck.TagRouteApply

/-! The first-order drop is linear in the dose. Each affected normalized entry moves by at most s² times the dose, including supplies added back to a previously released coordinate. -/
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

def profit (ρ : ℝ) (h : ℕ) := ρ/(4*h)
def curvature (H σ : ℝ) (s : ℕ) := H^3*(s:ℝ)^4/(4*σ)

variable (ok : U.Paid x h s k C)
include ok

lemma Paid.drift (hn : 0 < n) (hw : 0 < w) (hh : 0 < h)
    (density : ρ*n ≤ Fintype.card J) (low : α*w/2 ≤ k) (pos : 0 ≤ ρ) :
    U.cash C/((n:ℝ)*w)+innerN n (U.impulse w) x ≤ -profit ρ h*α := by
  rw [linear,← add_div,div_le_iff₀ (by positivity)]
  have c := ok.total
  have a : profit ρ h*α*((n:ℝ)*w) ≤ Fintype.card J*(k/(2*(h:ℝ))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right density (by positivity))
    rw [profit]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left low pos]
  linarith only [c,a]

omit [Fintype I] in
lemma Paid.impulse (hw : 0 < w) (u : (k:ℝ) ≤ α*w) (i : I) :
    |U.impulse w i| ≤ (s:ℝ)^2*α := by
  have d (j : ℕ) (e : j ≤ s*(s*k)) : (j:ℝ)/w ≤ (s:ℝ)^2*α := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (sq_nonneg _))
    rw [sq,mul_assoc]
    exact_mod_cast e
  have l : (U.take i:ℝ)/w ≤ (s:ℝ)^2*α := by
    by_cases e : s=0
    · exact d _ ((ok.take i).trans (by simp [e]))
    exact d _ ((ok.take i).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e)))
  have r := d _ (ok.back i)
  rw [Pile.impulse,Pi.sub_apply,Ledger.scaled,Ledger.scaled]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (U.back i:ℝ)/w by positivity],
    by linarith [show 0 ≤ (U.take i:ℝ)/w by positivity]⟩

end Pile

end AtgCheck.TagRoute
