import AtgCheck.TemplateProduct

/-! Lemma 9.2 uses real parameters and may charge different weights
to different motifs. All four rounding directions are explicit. -/
noncomputable section
namespace AtgCheck.Substitution
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Templates Templates.Batch Paper
open scoped Classical


structure Parameters where
  U : ℝ
  b : ℝ
  δ : ℝ
  q : ℝ
  z : ℕ
  M : ℕ
  u : 1 ≤ U
  positive : 0 < b
  allowance : 0 < δ
  peak : 0 < q
  precision : 1 ≤ z
  level : (z:ℝ) ≤ b*U

namespace Parameters
variable (p : Parameters)

def lowRate := ⌈(5*p.b+1)*p.q/p.δ⌉₊
def highBase := ((p.lowRate+p.M : ℕ):ℝ)*p.b + 3*p.b + 2
def highRate := ⌈p.highBase*p.q/p.δ⌉₊
def bits := ⌈p.b*p.U⌉₊
def mass := ⌊p.b*p.U⌋₊
def dL := ⌈(5*p.b+1)*p.U⌉₊
def dH := ⌈p.highBase*p.U⌉₊
def bottom := ⌈-(p.z:ℝ) - (p.b+2)*p.U⌉

lemma volume : 0 < p.b*p.U := mul_pos p.positive (zero_lt_one.trans_le p.u)

lemma enough {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (h : p.δ*p.U < p.q*m) :
    ⌈r*p.U⌉₊ ≤ ⌈r*p.q/p.δ⌉₊ * m := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  have step := (div_le_iff₀ p.allowance).mp (Nat.le_ceil (r*p.q/p.δ))
  apply le_of_mul_le_mul_right _ p.allowance
  linarith only [mul_le_mul_of_nonneg_left h.le hr,
    mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (α := ℝ) m)]

lemma below {j : ℤ} (h : j < p.bottom) :
    j ≤ -(p.z:ℤ) - p.bits := by
  have t := Int.lt_ceil.mp h
  have e := Nat.ceil_lt_add_one p.volume.le
  apply Int.cast_le (R := ℝ) |>.mp
  push_cast
  unfold bits
  linarith only [t,e,p.u]

lemma low {j : ℤ} (h : j < p.z) :
    j + (2*p.mass - (p.dL:ℤ)) ≤ -(p.z:ℤ) - p.bits := by
  have t : (j:ℝ)+1 ≤ p.z := by exact_mod_cast h
  have m := Nat.floor_le p.volume.le
  have e := Nat.ceil_lt_add_one p.volume.le
  have d : (5*p.b+1)*p.U ≤ (p.dL:ℝ) := Nat.le_ceil _
  apply Int.cast_le (R := ℝ) |>.mp
  push_cast
  unfold bits mass
  linarith only [t,m,e,d,p.u,p.level]

lemma high {j : ℤ} (h : p.bottom ≤ j) :
    (p.z:ℤ) ≤ j + (p.dH - (↑((p.lowRate+p.M)*p.mass):ℤ)) := by
  have t := Int.ceil_le.mp h
  have m := mul_le_mul_of_nonneg_left (Nat.floor_le p.volume.le)
    (Nat.cast_nonneg (α := ℝ) (p.lowRate+p.M))
  have d : p.highBase*p.U ≤ (p.dH:ℝ) := Nat.le_ceil _
  unfold highBase at d
  apply Int.cast_le (R := ℝ) |>.mp
  push_cast at m d ⊢
  unfold mass
  linarith only [t,m,d,p.level]

end Parameters
end AtgCheck.Substitution
