import AtgCheck.S16Digital
import AtgCheck.S16Lagrange
import OAI.NumberTheory.Transcendence.Tensor.Robust.Table

/-! The Laurent functional from Lemma 16.2. The same nonzero points
and multipliers work for every tensor entry and every support
contained in [-D,D]. Conjugating the variable before the value preserves
all degree bounds and extracts real parts coefficient by coefficient. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset
open scoped Classical ComplexConjugate
variable {D E : ℕ} {M N : ℝ} {f g : ℂ → ℂ}

open Interpolation OAI.NumberTheory.Transcendence.Tensor.Robust
namespace Radix

def realPart (f : ℂ → ℂ) (z : ℂ) := (f z + conj (f (conj z))) / 2

def keep (b : ℕ) (e : ℤ) : ℂ := if -(b:ℤ) ≤ e then 2^e else 0

def node {k : ℕ} (i : Nodes k) : ℂ := (i.val:ℂ)+1

theorem nonzero {k : ℕ} (i : Nodes k) : node i ≠ 0 := by
  rw [node,← Nat.cast_succ]
  exact_mod_cast Nat.succ_ne_zero i.val

theorem distinct (k : ℕ) : Function.Injective (node (k:=k)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))

def coefficient (D b : ℕ) (i : Nodes (2*D)) : ℂ :=
  node i ^ D * ∑ k : Nodes (2*D), weight node k i * keep b (k.val-D)

def extract (D b : ℕ) (f : ℂ → ℂ) :=
  ∑ i, coefficient D b i * realPart f (node i)

theorem monomial (b : ℕ) {e : ℤ} (h : -(D:ℤ) ≤ e ∧ e ≤ D) :
    ∑ i, coefficient D b i * node i ^ e = keep b e := by
  let j : Nodes (2*D) := ⟨(e+D).toNat,by omega⟩
  have je : (j.val:ℤ) = e+D := by unfold j; simp;omega
  have one (i : Nodes (2*D)) : node i ^ D * node i ^ e = node i ^ j.val := by
    rw [←zpow_natCast,←zpow_add₀ (nonzero i),←zpow_natCast,je,add_comm]
  have row (i : Nodes (2*D)) : coefficient D b i * node i ^ e =
      ∑ k : Nodes (2*D), keep b (k.val-D) * (weight node k i * node i ^ j.val) := by
    rw [coefficient, Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun k _ => by rw [←one];ring
  simp_rw [row]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,delta (distinct _)]
  simp [mul_ite,je]

theorem average (x : ℂ) : (x+conj x)/2 = (x.re:ℂ) := by
  rw [Complex.add_conj]
  push_cast
  ring

theorem expand (p : Expansion D M f) (z : ℂ) (hz : z ≠ 0) :
    realPart f z = ∑ i ∈ @univ p.idx p.inst, (p.c i).re * z ^ p.ex i := by
  rw [realPart,p.value z hz,p.value _ (by simpa using hz),map_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,map_zpow₀,starRingEnd_self_apply,← add_mul,←average]
    ring

theorem evaluate (p : Expansion D M f) (b : ℕ) :
    extract D b f = ∑ i ∈ @univ p.idx p.inst, (p.c i).re * keep b (p.ex i) := by
  simp_rw [extract,fun i => expand p (node i) (nonzero i),Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←monomial b (p.support i),Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem integral (h : Digital D M f) (b : ℕ) : DivBy (extract D b f) (-(b:ℤ)) := by
  obtain ⟨p⟩ := h
  rw [evaluate p]
  apply DivBy.sum
  intro i _
  obtain ⟨a,ha⟩ := (p.integral i).average
  rw [← average,ha,keep]
  split
  · rename_i hi
    exact DivBy.mono (d:=p.ex i) ⟨a,mul_comm ..⟩ hi
  simpa using DivBy.zero (-(b:ℤ))

lemma discarded (b : ℕ) (e : ℤ) : ‖2^e - keep b e‖ ≤ (2:ℝ)^(-(b:ℤ)) := by
  rw [keep]
  split
  · rw [sub_self,norm_zero];positivity
  rename_i ne
  rw [sub_zero,norm_zpow,Complex.norm_ofNat]
  exact zpow_le_zpow_right₀ (by norm_num) (le_of_not_ge ne)

theorem tail (h : Digital D M f) (b : ℕ) :
    ‖((f 2).re:ℂ) - extract D b f‖ ≤ M * (2:ℝ)^(-(b:ℤ)) := by
  obtain ⟨p⟩ := h
  have eq : ((f 2).re:ℂ) = realPart f 2 := by rw [realPart,map_ofNat,average]
  rw [eq, expand p _ (by norm_num),evaluate p,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right p.mass (by positivity :
    0 ≤ (2:ℝ)^(-(b:ℤ))))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (Complex.abs_re_le_norm _) (discarded _ _) (norm_nonneg _) (norm_nonneg _)

end Radix
end AtgCheck.Transfer
