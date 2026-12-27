import AtgCheck.TagRouteCatalyst
import AtgCheck.TagRouteDisplay

/-! Integral public counters. The dyadic grid clears the single fractional charge, so one denominator works for every choice of tags, histogram and multiplicity. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
variable {P : Params} {M d W j w : ℕ}

structure Units (P : Params) (M d : ℕ) : Prop where
  radius : P.M = M
  scale : P.fee = 1/(d:ℝ)
  pos : 0 < d

namespace Units
variable (units : Units P M d)

theorem dyadic (m : P.M = M) (t : P.t = 1/(2:ℝ)^W)
    (e : (W:ℝ)*P.p₀ = j) : Units P M (2^j) := by
  refine ⟨m,?_,by positivity⟩
  rw [Params.fee,t,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 2),e,Real.rpow_natCast,one_div,Nat.cast_pow,Nat.cast_ofNat]

def diagonal (P : Params) := (⌈√2*P.M⌉:ℤ).toNat
def crossing (P : Params) (M d : ℕ) (A : Lines) := (M*A.radial+diagonal P*A.diagonal)*d
def small (d w : ℕ) (A : Lines) := A.horizontal*d+A.pads*w

lemma angle (P : Params) : (diagonal P:ℝ) = Kind.cost P.M .diagonal := by
  have e : 0 ≤ (⌈√2*P.M⌉:ℤ) := Int.ceil_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) P.radius.le)
  rw [diagonal,← Int.cast_natCast,Int.toNat_of_nonneg e]
  rfl

include units

lemma cross (A : Lines) :
    (crossing P M d A:ℝ)/d = A.cross P := by
  rw [crossing,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr units.pos.ne'),
    Lines.cross,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,angle,units.radius]

lemma flat (A : Lines) (w : ℕ) :
    (small d w A:ℝ)/d = A.short P w := by
  rw [small,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr units.pos.ne'),
    Lines.short,Bill.padding,units.scale]
  ring

lemma size : 0 < M := Nat.cast_pos.mp (P.radius.trans_eq units.radius)

end Units
end Traffic

end AtgCheck.TagRoute
