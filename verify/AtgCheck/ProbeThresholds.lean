import AtgCheck.ProbeSums

/-! The two-way penalty, the special case s = 1, and the padding-adjusted Bregman charge computed on the g⁻² grid. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Exact
open AtgCheck.Probe.Dyadic
variable {n N W m g j : ℕ}

namespace Setup
variable (p : Setup)

def penalty : Ratio :=
  if p.d^8*p.a < p.b then ⟨↑(p.d^8:ℕ),p.W^2⟩ else ⟨p.b,p.W^2*p.a⟩

def average (x : p.Values k) : Ratio :=
  ⟨(∑ i, (x (.inl i) : ℤ)) - (p.step*p.n : ℕ),p.step*p.n⟩

def excess (x : p.Values k) : Ratio :=
  let a := (p.potential x).sub p.penalty
  if p.a=p.b then a.larger (p.average x) else a

def reserve (m : ℕ) : Ratio := ⟨m,p.n*2^p.power⟩
def scaled (r : Ratio) : Ratio := ⟨p.a*r.num,2*p.b*r.den⟩
def margin (m : ℕ) (x y : p.Values k) := (p.scaled (p.loss y x)).sub (p.reserve m)

def heavy (x : p.Values k) :=
  p.b*p.n*p.N*p.step^2 ≤ p.a*p.d^4*(∑ j, (x (.inr j)-p.pivot)^2)

variable {p} (h : p.Valid)
include h

lemma penalty_den : 0 < p.penalty.den := by
  have := h.scale
  have := h.weight
  unfold penalty
  split <;> dsimp only <;> positivity

lemma penalty_eq (k : ℕ) : p.penalty.value = (p.parameters h k).j p.s := by
  have a : 0 < (p.a:ℝ) := Nat.cast_pos.mpr h.weight
  have e : 0 < (p.d:ℝ) := by unfold Setup.d;positivity
  have w := h.scale
  have bb := h.den
  have z : 1/(((1/(p.d:ℝ))^2)^4) = (p.d:ℝ)^8 := by
    rw [← pow_mul,← one_div_pow,one_div_div,div_one]
  simp only [Params.j,Params.β,Params.T,parameters,s,z,one_div_div]
  unfold penalty
  split
  next low =>
    rw [min_eq_right ((le_div_iff₀ a).mpr (by exact_mod_cast low.le)),Ratio.value]
    push_cast
    ring
  next high =>
    rw [min_eq_left ((div_le_iff₀ a).mpr (by exact_mod_cast le_of_not_gt high)),Ratio.value]
    push_cast
    ring

theorem average_eq (x : p.Values k) : (p.average x).value = mean (p.decode x)-1 := by
  have := h.nonzero
  have := p.npos
  simp only [average,Ratio.value,mean,totalN,data,decode,unscale,← sum_div]
  push_cast
  field_simp

theorem excess_eq (x : p.Values k) :
    (p.excess x).value = (p.parameters h k).excess p.s (p.decode x) := by
  have := p.npos
  have := h.nonzero
  have d : 0 < (p.potential x).den := denom_pos h _
  have v : 0 < ((p.potential x).sub p.penalty).den :=
    Nat.mul_pos d (penalty_den h)
  have z : 0 < (p.average x).den := Nat.mul_pos h.nonzero p.npos
  simp only [excess,Params.excess,h.one]
  split
  · rw [Ratio.larger_eq v z,average_eq h,Ratio.sub_eq d (penalty_den h),
      potential_eq h,penalty_eq h k]
  · rw [Ratio.sub_eq d (penalty_den h),potential_eq h,penalty_eq h k]

theorem margin_eq (m : ℕ) (x y : p.Values k) :
    (p.margin m x y).value = (p.parameters h k).margin p.s m (p.decode y) (p.decode x) := by
  have a := h.den
  have := p.npos
  have d : 0 < (p.loss y x).den := denom_pos h _
  have v : 0 < (p.scaled (p.loss y x)).den := Nat.mul_pos (by positivity) d
  have u : 0 < (p.reserve m).den := by simp only [reserve];positivity
  rw [margin,Ratio.sub_eq v u,Params.margin,← loss_eq h,Params.padding,padding]
  simp only [Ratio.value,scaled,reserve,s]
  push_cast
  field_simp

theorem heavy_eq (x : p.Values k) :
    p.heavy x ↔ (p.parameters h k).Heavy p.s (p.decode x) := by
  have e : 0 < (p.d:ℝ) := by unfold Setup.d;positivity
  have a := h.den
  have b := h.nonzero
  simp only [Params.Heavy,Params.T,parameters,Params.sum_sq,Params.v,signed,decode,
    h.hinge_eq,div_pow,← sum_div,s,heavy,Fintype.sum_prod_type]
  field_simp
  norm_cast
  ring_nf

end Setup
end Exact

end AtgCheck.Probe
