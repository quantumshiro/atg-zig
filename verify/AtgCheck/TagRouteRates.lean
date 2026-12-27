import AtgCheck.TagRouteAccounts

/-! Order of the choices. The extra-code tolerance and structural buffers are fixed before c. The two accuracy rates then depend on c alone, independently of height or multiplicity. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Hardware
open Calibration Subdivision AtgCheck.Probe.Dyadic
variable [NeZero k] [NeZero l] {P : Params} {W g w L H : ℕ}
  {K : Kit P k W l}


open Traffic
namespace Rates
variable (C : ClockFor K) (B c U : ℕ)

def extra := Traffic.price C.localRules
def allowance := 1/(2*(extra C+1)*((C.spec.steps:ℝ)+1))

omit [NeZero k] in
lemma nn : 0 ≤ extra C := by
  have e : 0 ≤ C.localRules.b := by
    rw [C.fixed.label]
    exact zero_le_one.trans (Neighborhood.bounds ..).1
  exact mul_nonneg ((mul_nonneg (Nat.cast_nonneg _) e).trans (tree C)) (Nat.cast_nonneg _)

omit [NeZero k] in
lemma pos : 0 < allowance C := by
  have a := nn C
  unfold allowance
  positivity

omit [NeZero k] in
lemma bills : extra C*C.spec.steps*(2*allowance C) ≤ 1 := by
  have a := nn C
  unfold allowance
  rw [← mul_assoc,← div_eq_mul_one_div,div_le_one (by positivity)]
  linarith only [a,Nat.cast_nonneg (α:=ℝ) C.spec.steps]

def factor (B c : ℕ) := B+c+1

def spec (hu : 0 < U) : Substitution.Parameters where
  U := U
  b := factor B c
  δ := allowance C
  q := C.localRules.q
  z := (c+1)*U
  M := Motif.Picture.margin C.localRules.q C.localRules.s
  u := Nat.one_le_cast.mpr hu
  positive := Nat.cast_pos.mpr (Nat.succ_pos _)
  allowance := pos C
  peak := Nat.cast_pos.mpr C.fixed.quantum
  precision := Nat.mul_pos (Nat.succ_pos _) hu
  level := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold factor;omega)) (by positivity)

def low := (spec C B c 1 Nat.zero_lt_one).lowRate
def high := (spec C B c 1 Nat.zero_lt_one).highRate

omit [NeZero k] in
theorem uniform (hu : 0 < U) :
    (spec C B c U hu).lowRate = low C B c ∧
    (spec C B c U hu).highRate = high C B c ∧
    (spec C B c U hu).mass = factor B c*U := by
  refine ⟨rfl,rfl,?_⟩
  change ⌊(factor B c:ℝ)*U⌋₊ = _
  rw [← Nat.cast_mul,Nat.floor_natCast]

omit [NeZero k] in
lemma safe (hu : 0 < U) (size : C.spec.steps ≤ U) :
    Digit.Chain.safe (spec C B c U hu) C.spec.steps U c :=
  ⟨size.trans Nat.lt_two_pow_self.le,le_rfl⟩

omit [NeZero k] in
lemma digits (hu : 0 < U) :
    ((B*U:ℕ):ℝ) ≤ (spec C B c U hu).b*(spec C B c U hu).U := by
  change ((B*U:ℕ):ℝ) ≤ (factor B c:ℝ)*U
  exact_mod_cast Nat.mul_le_mul_right U (show B ≤ factor B c by unfold factor;omega)

end Rates
end Hardware

end AtgCheck.TagRoute
