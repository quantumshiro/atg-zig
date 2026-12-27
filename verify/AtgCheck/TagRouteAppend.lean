import AtgCheck.TagRouteCuts

/-! Successive histories append one exponent and two charged widths. Old window and cutoff checks remain in force at every prefix. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Meter
open Substitution
variable {p : Parameters} (R : Meter l) (j : ℤ) (u v : ℕ)

def append : Meter (l+1) where
  step := Fin.snoc R.step j
  low := Fin.snoc R.low u
  high := Fin.snoc R.high v
  gross := R.gross
  cross := R.cross
  short := R.short
  enabled := R.enabled

lemma exponent_append : (R.append j u v).exponent = R.exponent + j := by
  simp [exponent,append,Fin.sum_univ_castSucc]

lemma old_cast (i : Fin l) : (R.append j u v).old i.castSucc = R.old i := by
  simp [old,append,Fin.sum_Iio_castSucc]

lemma old_last : (R.append j u v).old (Fin.last l) = R.exponent := by
  have e : Iio (Fin.last l) = univ.filter (· < Fin.last l) := by
    ext; simp only [mem_Iio,mem_filter,mem_univ,true_and]
  rw [old,e,sum_filter]
  simp [append,Fin.sum_univ_castSucc,exponent]

lemma accept_append :
    (R.append j u v).accepts p ↔ R.accepts p ∧ Digit.Tray.threshold p R.exponent ∧
    (u:ℝ) ≤ p.δ*p.U ∧ (v:ℝ) ≤ p.δ*p.U := by
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · have e := h i.castSucc
      rw [old_cast] at e
      simpa [append] using e
    have e := h (Fin.last l)
    rw [old_last] at e
    simpa [append] using e
  rintro ⟨h,e⟩ i
  induction i using Fin.lastCases with
  | last =>
    rw [old_last]
    simpa [append] using e
  | cast i =>
    rw [old_cast]
    simpa [append] using h i

lemma bounded_append (a : R.bounded p) (e : |j| ≤ (p.slope*p.mass:ℕ)) :
    (R.append j u v).bounded p := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa [append] using e
  | cast i => simpa [append] using a i

end Meter

end AtgCheck.TagRoute
