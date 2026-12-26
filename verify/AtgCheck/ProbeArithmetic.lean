import AtgCheck.ProbeCounts

/-! An integer specification of the grid formulas. Power denotes Wp₀ and distances are represented by integer numerators over g². -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset


namespace Exact
open AtgCheck.Probe.Dyadic


structure Setup where
  g : ℕ
  W : ℕ
  M : ℕ
  power : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

namespace Setup
variable (p : Setup)

def n := 2^p.g
def N := stages p.W
def step := p.g^2
def pivot := p.M*p.step
def d := 2^p.W
def box (k : ℕ) := p.N^2+2*k*p.N*(p.M+1)^2
def s := (p.a:ℝ)/p.b
def price := (p.power:ℝ)/p.W
def unscale (u : ℕ) := (u:ℝ)/p.step
def dataBound := p.N*p.step
def signedBound := p.pivot+p.step
def hit (k u : ℕ) := p.b*p.step^2 ≤ 4*k*p.a*p.d^4*(u-p.pivot)^2

structure Valid : Prop where
  height : 0 < p.g
  scale : 0 < p.W
  radius : 0 < p.M
  rising : p.W < p.power
  weight : 0 < p.a
  fraction : p.a ≤ p.b

instance : Decidable p.Valid :=
  decidable_of_iff (0 < p.g ∧ 0 < p.W ∧ 0 < p.M ∧ p.W < p.power ∧ 0 < p.a ∧ p.a ≤ p.b)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
      fun h => ⟨h.height,h.scale,h.radius,h.rising,h.weight,h.fraction⟩⟩

instance (k u : ℕ) : Decidable (p.hit k u) := by unfold hit;infer_instance
instance : NeZero p.n := ⟨by unfold n;positivity⟩
instance : NeZero p.N := inferInstanceAs (NeZero (stages p.W))

def parameters (h : p.Valid) (k : ℕ) : Params :=
  ⟨p.M,coefficient k p.W p.M,p.W,1/p.d,p.price,
    Nat.cast_pos.mpr h.radius,Rat.cast_pos.mpr (coefficient_pos k p.M h.scale),
    Nat.cast_pos.mpr h.scale,by unfold d; positivity⟩

lemma coeff (h : p.Valid) (k : ℕ) :
    (p.parameters h k).c = 1/((p.W:ℝ)^4*p.box k) := by
  simp only [parameters,coefficient,box,N,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  push_cast
  rw [div_mul_eq_div_div]

lemma padding (h : p.Valid) (k : ℕ) :
    (p.parameters h k).fee = 1/(2:ℝ)^p.power := by
  have e : 0 < (p.W:ℝ) := Nat.cast_pos.mpr h.scale
  simp only [Params.fee,parameters,d,price,Nat.cast_pow,Nat.cast_ofNat]
  rw [← one_div_pow,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    mul_div_cancel₀ _ e.ne',Real.rpow_natCast,one_div_pow]

lemma cost (h : p.Valid) (k : ℕ) :
    (p.parameters h k).B p.N = (p.d:ℝ)^4/((p.W:ℝ)^4*p.N) := by
  have e : 0 < (p.d:ℝ) := by unfold Setup.d; positivity
  simp only [Params.B,Params.α,Params.T,parameters]
  field_simp

lemma npos : 0 < p.n := NeZero.pos _
lemma Npos : 0 < p.N := NeZero.pos _
lemma basepos (k : ℕ) : 0 < p.box k := Nat.add_pos_left (pow_pos p.Npos _) _

variable {p} (h : p.Valid)
namespace Valid
include h
lemma nonzero : 0 < p.step := pow_pos h.height _
lemma den : 0 < p.b := h.weight.trans_le h.fraction
lemma spos : 0 < p.s := div_pos (Nat.cast_pos.mpr h.weight) (Nat.cast_pos.mpr h.den)
lemma unit : p.s ≤ 1 := (div_le_one (by exact_mod_cast h.den)).mpr (by exact_mod_cast h.fraction)
lemma price_gt : 1 < p.price := (one_lt_div (by exact_mod_cast h.scale)).mpr (by exact_mod_cast h.rising)

lemma one : p.s = 1 ↔ p.a = p.b := by
  rw [Setup.s,div_eq_one_iff_eq (show (p.b:ℝ)≠0 from (Nat.cast_pos.mpr h.den).ne'),Nat.cast_inj]

lemma hinge_eq (u : ℕ) : hinge p.M (p.unscale u) = ((u-p.pivot:ℕ):ℝ)/p.step := by
  have d : 0 < (p.step:ℝ) := Nat.cast_pos.mpr h.nonzero
  have e : p.unscale u - (p.M:ℝ) = ((u:ℝ)-p.pivot)/p.step := by
    rw [Setup.unscale,pivot,Nat.cast_mul]
    field_simp
  rw [hinge,e]
  rcases le_total p.pivot u with hu|hu
  · rw [Nat.cast_sub hu,max_eq_left (div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr hu)) d.le)]
  · rw [Nat.sub_eq_zero_of_le hu,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (Nat.cast_le.mpr hu)) d.le)]
end Valid
end Setup
end Exact

end AtgCheck.Probe
