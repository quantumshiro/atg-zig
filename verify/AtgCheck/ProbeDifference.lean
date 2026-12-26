import AtgCheck.ProbeOrdering

/-! Integer squared displacements and all three hinge-crossing formulas, including an exact hit of the hinge. -/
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

def gap (u v : ℕ) := (max u v - min u v)^2
def crossing (m u v : ℕ) :=
  if u ≤ m then (v-m)^2
  else if m ≤ v then gap u v
  else (u-m)*((u-m)+2*(m-v))

lemma gap_eq (u v : ℕ) : (gap u v:ℝ) = ((v:ℝ)-u)^2 := by
  rw [gap,Nat.cast_pow,Nat.cast_sub min_le_max]
  rcases le_total u v with h|h
  · rw [max_eq_right h,min_eq_left h]
  · rw [max_eq_left h,min_eq_right h]
    ring

lemma cross_eq (m u v : ℕ) : (crossing m u v:ℝ) =
    ((v-m:ℕ):ℝ)^2-((u-m:ℕ):ℝ)^2-2*((u-m:ℕ):ℝ)*((v:ℝ)-u) := by
  rw [crossing]
  split
  next h => simp [Nat.sub_eq_zero_of_le h]
  next h =>
    rw [Nat.cast_sub (le_of_not_ge h)]
    split
    next y => rw [gap_eq,Nat.cast_sub y]; ring
    next y =>
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (le_of_not_ge h),
        Nat.cast_sub (le_of_not_ge y),Nat.sub_eq_zero_of_le (le_of_not_ge y)]
      push_cast
      ring

namespace Setup
variable {p : Setup} (h : p.Valid)
lemma gap_scaled (u v : ℕ) :
    (gap u v:ℝ)/p.step^2 = (p.unscale v-p.unscale u)^2 := by
  rw [gap_eq,Setup.unscale,Setup.unscale,← sub_div,div_pow]

include h
lemma crossed (u v : ℕ) :
    (crossing p.pivot u v:ℝ)/p.step^2 =
      hinge p.M (p.unscale v)^2-hinge p.M (p.unscale u)^2-
        2*hinge p.M (p.unscale u)*(p.unscale v-p.unscale u) := by
  rw [h.hinge_eq,h.hinge_eq,cross_eq,unscale,unscale]
  have := h.nonzero
  field_simp

lemma rem (q : Atom) (e : q.center=p.M) (u v : ℕ) :
    q.rem (p.unscale v) (p.unscale u) =
      q.c*((gap u v:ℝ)/p.step^2)+q.b*((crossing p.pivot u v:ℝ)/p.step^2) := by
  rw [Atom.rem,Atom.value,Atom.value,Atom.grad,e,gap_scaled ..,crossed h]
  ring

end Setup
end Exact

end AtgCheck.Probe
