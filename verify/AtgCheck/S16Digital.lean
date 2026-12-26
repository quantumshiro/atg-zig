import AtgCheck.S16Perturb
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-! A signed Gaussian Laurent expansion. Multiple terms may share
an exponent. Keeping a bound on the sum of their absolute values
also bounds every coefficient after collecting like terms. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset
open scoped Classical ComplexConjugate
variable {D E : ℕ} {M N : ℝ} {f g : ℂ → ℂ}

def Gaussian (z : ℂ) : Prop := ∃ a b : ℤ, z = a + b * Complex.I

namespace Gaussian
theorem int (a : ℤ) : Gaussian a := ⟨a,0,by simp⟩
theorem mul {x y : ℂ} (u : Gaussian x) (v : Gaussian y) : Gaussian (x*y) := by
  obtain ⟨a,b,rfl⟩ := u
  obtain ⟨c,d,rfl⟩ := v
  refine ⟨a*c-b*d,a*d+b*c,?_⟩
  push_cast
  linear_combination (b:ℂ)*d*Complex.I_sq
theorem average {x : ℂ} (u : Gaussian x) : ∃ a : ℤ, (x+conj x)/2 = a := by
  obtain ⟨a,b,rfl⟩ := u
  refine ⟨a,?_⟩
  simp only [map_add,map_mul,map_intCast,Complex.conj_I]
  ring
end Gaussian

structure Expansion (D : ℕ) (M : ℝ) (f : ℂ → ℂ) where
  idx : Type
  inst : Fintype idx
  ex : idx → ℤ
  c : idx → ℂ
  support : ∀ i, -(D:ℤ) ≤ ex i ∧ ex i ≤ D
  integral : ∀ i, Gaussian (c i)
  mass : ∑ i ∈ @univ idx inst, ‖c i‖ ≤ M
  value : ∀ z : ℂ, z ≠ 0 → f z = ∑ i ∈ @univ idx inst, c i * z ^ ex i

abbrev Digital (D : ℕ) (M : ℝ) (f : ℂ → ℂ) := Nonempty (Expansion D M f)

namespace Digital

theorem mono (p : Digital D M f) (he : D ≤ E) (hm : M ≤ N) : Digital E N f := by
  obtain ⟨x⟩ := p
  exact ⟨{x with support := fun i => by have := x.support i;omega, mass := x.mass.trans hm}⟩

theorem digit {e : ℤ} (h : -(D:ℤ) ≤ e ∧ e ≤ D) {c : ℂ} (g : Gaussian c)
    (hc : ‖c‖ ≤ M) : Digital D M (fun z => c*z^e) :=
  ⟨{idx := Unit, inst := inferInstance, ex := fun _ => e, c := fun _ => c
    support := fun _ => h
    integral := fun _ => g
    mass := by simpa
    value := by simp}⟩

theorem constant {c : ℂ} (g : Gaussian c) (hc : ‖c‖ ≤ M) : Digital D M (fun _ => c) := by
  simpa using digit (D:=D) (e:=0) (by simp) g hc

theorem zero (D : ℕ) : Digital D 0 (fun _ => 0) :=
  constant (by simpa using Gaussian.int 0) (by simp)

theorem one : Digital 0 1 (fun _ => 1) :=
  constant (by simpa using Gaussian.int 1) (by simp)

theorem add (p : Digital D M f) (q : Digital D N g) : Digital D (M+N) (fun z => f z + g z) := by
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  let _ := x.inst
  let _ := y.inst
  refine ⟨{idx := x.idx ⊕ y.idx, inst := inferInstance
           ex := Sum.elim x.ex y.ex, c := Sum.elim x.c y.c
           support := ?_,integral := ?_,mass := ?_,value := ?_}⟩
  · exact Sum.rec (fun i => x.support i) (fun i => y.support i)
  · exact Sum.rec (fun i => x.integral i) (fun i => y.integral i)
  · rw [Fintype.sum_sum_type]
    exact add_le_add x.mass y.mass
  intro z hz
  rw [x.value z hz,y.value z hz,Fintype.sum_sum_type]
  rfl

theorem mul (p : Digital D M f) (q : Digital E N g) :
    Digital (D+E) (M*N) (fun z => f z * g z) := by
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  let _ := x.inst
  let _ := y.inst
  refine ⟨{idx := x.idx × y.idx, inst := inferInstance
           ex := fun i => x.ex i.1 + y.ex i.2, c := fun i => x.c i.1 * y.c i.2
           support := ?_,integral := ?_,mass := ?_,value := ?_}⟩
  · intro i
    have := x.support i.1
    have hy := y.support i.2
    omega
  · exact fun i => (x.integral i.1).mul (y.integral i.2)
  · rw [Fintype.sum_prod_type]
    simp_rw [norm_mul,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_le_mul x.mass y.mass (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans x.mass)
  intro z hz
  rw [x.value z hz,y.value z hz,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [zpow_add₀ hz]; ring

theorem pow (p : Digital D M f) (k : ℕ) :
    Digital (k*D) (M^k) (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k h => simpa only [Nat.succ_mul,pow_succ] using h.mul p

theorem sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (t : ι → ℂ → ℂ)
    (p : ∀ i ∈ s, Digital D (w i) (t i)) :
    Digital D (∑ i ∈ s, w i) (fun z => ∑ i ∈ s, t i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero D
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (p i (by simp)).add (ih fun j hj => p j (by simp [hj]))

theorem prod {ι : Type} (s : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (t : ι → ℂ → ℂ)
    (p : ∀ i ∈ s, Digital (d i) (w i) (t i)) :
    Digital (∑ i ∈ s, d i) (∏ i ∈ s, w i) (fun z => ∏ i ∈ s, t i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (p i (by simp)).mul (ih fun j hj => p j (by simp [hj]))

end Digital
end AtgCheck.Transfer
