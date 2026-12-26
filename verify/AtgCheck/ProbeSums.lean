import AtgCheck.ProbeDifference

/-! Common denominators of the exact value, divergence and coordinate gradient. Ratios can be compared by cross products. -/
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

structure Ratio where
  num : ℤ
  den : ℕ
  deriving DecidableEq

namespace Ratio

def value (x : Ratio) := (x.num:ℝ)/x.den
def sub (x y : Ratio) : Ratio := ⟨x.num*y.den-y.num*x.den,x.den*y.den⟩
def larger (x y : Ratio) := if x.num*y.den > y.num*x.den then x else y

lemma sub_eq {x y : Ratio} (a : 0 < x.den) (b : 0 < y.den) :
    (x.sub y).value = x.value-y.value := by
  simp only [sub,value]
  push_cast
  field_simp

lemma larger_eq {x y : Ratio} (a : 0 < x.den) (b : 0 < y.den) :
    (x.larger y).value = max x.value y.value := by
  have e : y.value < x.value ↔ x.num*y.den > y.num*x.den := by
    rw [value,value,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [larger]
  split
  next h => exact (max_eq_left (e.mpr h).le).symm
  next h => exact (max_eq_right (le_of_not_gt (fun t => h (e.mp t)))).symm

end Ratio

namespace Setup
variable (p : Setup)

def denominator (k : ℕ) := p.W^4*p.box k*p.N*p.n*p.step^2
def score (k q r : ℕ) : Ratio :=
  ⟨↑(p.N*q+p.d^4*p.box k*r),p.denominator k⟩

def total (q r : p.Values k) := p.score k (∑ i, q i) (∑ j, r (.inr j))

def potential (x : p.Values k) :=
  p.total (k:=k) (fun i => (x i)^2) (fun i => (x i-p.pivot)^2)

def loss (y x : p.Values k) :=
  p.total (k:=k) (fun i => gap (x i) (y i)) (fun i => crossing p.pivot (x i) (y i))

def derivative (x : p.Values k) (i : Item p.n p.N k) : Ratio :=
  let v := match i with
    | .inl _ => 0
    | .inr _ => x i-p.pivot
  ⟨↑(2*(p.N*x i+p.d^4*p.box k*v):ℕ),p.W^4*p.box k*p.N*p.step⟩

variable {p} (h : p.Valid)
include h

lemma denom_pos (k : ℕ) : 0 < p.denominator k := by
  have := h.scale
  have := p.basepos k
  have := h.nonzero
  have := p.npos
  have := p.Npos
  unfold denominator
  positivity

theorem total_eq (q r : p.Values k) : (p.total q r).value =
    totalN p.n (fun i => ((p.parameters h k).atom i).c*((q i:ℝ)/p.step^2)
      + ((p.parameters h k).atom i).b*((r i:ℝ)/p.step^2)) := by
  have w := h.scale
  have e := p.basepos k
  have d := h.nonzero
  have := p.npos
  have := p.Npos
  simp only [total,score,Ratio.value,denominator,totalN,Fintype.sum_sum_type,Params.atom,
    zero_mul,sum_const_zero,sum_add_distrib,← mul_sum,← sum_div,p.coeff,p.cost]
  push_cast
  field_simp
  ring

theorem potential_eq (x : p.Values k) :
    (p.potential x).value = (p.parameters h k).f (p.decode x) := by
  rw [potential,total_eq h]
  unfold Params.f Family.value
  congr 1
  funext i
  rw [Atom.value,decode]
  have e : ((p.parameters h k).atom i).center=p.M := by cases i <;> rfl
  rw [e,h.hinge_eq,unscale,div_pow,div_pow,Nat.cast_pow,Nat.cast_pow]

theorem loss_eq (y x : p.Values k) :
    (p.loss y x).value = (p.parameters h k).D (p.decode y) (p.decode x) := by
  rw [loss,total_eq h,Params.D,Family.exact_divergence]
  congr 1
  funext i
  exact (rem h _ (by cases i <;> rfl) _ _).symm

theorem derivative_eq (x : p.Values k) (i : Item p.n p.N k) :
    (p.derivative x i).value = (p.parameters h k).grad (p.decode x) i := by
  have w := h.scale
  have e := p.basepos k
  have d := h.nonzero
  have := p.Npos
  cases i <;>
    simp only [derivative,Ratio.value,Params.grad,Family.grad,Atom.grad,Params.atom,p.coeff,p.cost,
      decode,zero_mul,add_zero,mul_zero] <;> push_cast
  · rw [unscale]
    field_simp
  · change _ = 2*(_+_*hinge p.M _)
    rw [h.hinge_eq,unscale]
    field_simp

end Setup
end Exact

end AtgCheck.Probe
