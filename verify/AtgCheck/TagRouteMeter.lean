import AtgCheck.TagRouteCall

/-! A finite list of integer counters for a cell. Lengths are numerators on one fixed denominator. Tests use prefix exponents and independent weighted cutoffs in both masks. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open Substitution

structure Meter (l : ℕ) where
  step : Fin l → ℤ
  low : Fin l → ℕ
  high : Fin l → ℕ
  gross : ℕ
  cross : ℕ
  short : ℕ
  enabled : ℕ

namespace Meter

variable (R : Meter l) (p : Parameters)

def join [Fintype I] (S : I → Meter l) : Meter l where
  step i := ∑ j, (S j).step i
  low i := ∑ j, (S j).low i
  high i := ∑ j, (S j).high i
  gross := ∑ j, (S j).gross
  cross := ∑ j, (S j).cross
  short := ∑ j, (S j).short
  enabled := ∑ j, (S j).enabled

def old (i : Fin l) := ∑ j ∈ Iio i, R.step j
def exponent := ∑ i, R.step i
def extra := ∑ i, (R.low i + R.high i)

def accepts := ∀ i, Digit.Tray.threshold p (R.old i) ∧
  (R.low i:ℝ) ≤ p.δ*p.U ∧ (R.high i:ℝ) ≤ p.δ*p.U

def bounded := ∀ i, |R.step i| ≤ (p.slope*p.mass:ℕ)

def scalar := if R.accepts p then (2:ℚ)^R.exponent else 0

lemma valid (h : R.accepts p) :
    (R.extra:ℝ) ≤ l*(2*p.δ*p.U) := by
  unfold extra
  rw [Nat.cast_sum]
  apply le_trans (sum_le_card_nsmul _ _ (2*p.δ*p.U) (fun i _ => ?_))
  · simp
  rw [Nat.cast_add]
  linarith only [(h i).2.1,(h i).2.2]

lemma level (h : R.bounded p) :
    |R.exponent| ≤ (l*(p.slope*p.mass) : ℕ) := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_card_nsmul univ (fun i => |R.step i|) ((p.slope*p.mass:ℕ):ℤ)
    (fun i _ => h i)

lemma size (h : R.bounded p) : |(R.exponent:ℝ)| ≤ l*((p.slope:ℝ)*p.b)*p.U := by
  have a : |(R.exponent:ℝ)| ≤ (l:ℝ)*(p.slope*p.mass) := by exact_mod_cast R.level p h
  refine a.trans ?_
  unfold Parameters.mass
  have b := mul_le_mul_of_nonneg_left (Nat.floor_le p.volume.le)
    (Nat.cast_nonneg (α:=ℝ) (l*p.slope))
  push_cast at b
  linarith only [b]

end Meter

end AtgCheck.TagRoute
