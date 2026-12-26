import AtgCheck.S16Lagrange
import AtgCheck.S16Certificate
import Mathlib.Data.Fin.Tuple.Basic

/-! Hierarchical unisolvent grids. The fibers over different base
points need not use the same list of last-coordinate samples. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}

abbrev Grid (n D : ℕ) := Fin n → Nodes D
abbrev Domain (n : ℕ) := Fin n → ℂ
def mono (β : Grid n D) (x : Domain n) := ∏ i, x i ^ (β i).val

structure Scheme (n D : ℕ) where
  point : Grid n D → Domain n
  multiplier : Grid n D → Grid n D → ℂ
  exact_on : ∀ α β, ∑ i, multiplier α i * mono β (point i) = if α = β then 1 else 0

def single (D : ℕ) : Scheme 0 D where
  point _ := Fin.elim0
  multiplier _ _ := 1
  exact_on α β := by simp [mono,Subsingleton.elim α β,Grid]

def nextGrid (base : Scheme n D) (x : Grid n D → Nodes D → ℂ) (i : Grid (n+1) D) :
    Domain (n+1) := Fin.cons (x (Fin.tail i) (i 0)) (base.point (Fin.tail i))

def combine (base : Scheme n D) (x : Grid n D → Nodes D → ℂ)
    (inj : ∀ i, Function.Injective (x i)) : Scheme (n+1) D where
  point := nextGrid base x
  multiplier α i := base.multiplier (Fin.tail α) (Fin.tail i) * weight (x (Fin.tail i)) (α 0) (i 0)
  exact_on α β := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Nodes D)),
      Fintype.sum_prod_type,Finset.sum_comm]
    have row (i : Grid n D) :
        ∑ j, base.multiplier (Fin.tail α) i * weight (x i) (α 0) j *
          (x i j ^ (β 0).val * mono (Fin.tail β) (base.point i)) =
          (base.multiplier (Fin.tail α) i * mono (Fin.tail β) (base.point i)) *
          (if α 0 = β 0 then 1 else 0) := by
      rw [← delta (inj i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have pm (i : Grid n D) (j : Nodes D) :
        mono β (nextGrid base x (Fin.cons j i)) =
          x i j ^ (β 0).val * mono (Fin.tail β) (base.point i) := by
      rw [mono,Fin.prod_univ_succ]
      simp [nextGrid,mono,Fin.tail]
    change ∑ i : Grid n D, ∑ j : Nodes D, base.multiplier (Fin.tail α) i *
      weight (x i) (α 0) j * mono β (nextGrid base x (Fin.cons j i)) = _
    simp only [pm,row,← Finset.sum_mul,base.exact_on]
    have eq : α = β ↔ α 0 = β 0 ∧ Fin.tail α = Fin.tail β := by
      constructor
      · intro e;rw [e];exact ⟨rfl,rfl⟩
      rintro ⟨h,e⟩
      exact (Fin.cons_self_tail α).symm.trans (by rw [h,e,Fin.cons_self_tail])
    simp only [eq]
    by_cases h : α 0 = β 0 <;> simp [h]

theorem card_grid (n D : ℕ) : Fintype.card (Grid n D) = (D+1)^n := by
  simp [Grid,Nodes]

/-- Coefficients of actual multivariate polynomials of total degree at most D. -/
theorem Scheme.recover (g : Scheme n D) {p : MvPolynomial (Fin n) ℂ} (h : p.totalDegree ≤ D)
    (a : Fin n →₀ ℕ) (b : Grid n D) (hb : ∀ i, (b i).val = a i) :
    p.coeff a = ∑ i, g.multiplier b i * MvPolynomial.eval (g.point i) p := by
  have deg (m : Fin n →₀ ℕ) (hm : m ∈ p.support) (j : Fin n) : m j < D+1 := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans h)
    by_cases hj : j ∈ m.support
    · exact Finset.single_le_sum (f:=fun k => m k) (fun _ _ => Nat.zero_le _) hj
    exact (Finsupp.notMem_support_iff.mp hj).le.trans (Nat.zero_le _)
  have row (m : Fin n →₀ ℕ) (hm : m ∈ p.support) :
      ∑ i, g.multiplier b i * (p.coeff m * ∏ j, (g.point i j) ^ (m j)) =
        if a = m then p.coeff m else 0 := by
    let β : Grid n D := fun j => ⟨m j,deg m hm j⟩
    have e : b = β ↔ a = m := by
      constructor
      · intro r
        ext j
        exact (hb j).symm.trans (congrArg Fin.val (congrFun r j))
      exact fun e => funext fun j => Fin.ext ((hb j).trans (DFunLike.congr_fun e j))
    calc
      _ = p.coeff m * ∑ i, g.multiplier b i * mono β (g.point i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mono,β]
        ring
      _ = _ := by rw [g.exact_on]; simp [e]
  simp_rw [MvPolynomial.eval_eq',Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_congr rfl row,Finset.sum_ite_eq]
  by_cases ha : a ∈ p.support
  · simp [ha]
  simp [ha,MvPolynomial.notMem_support_iff.mp ha]

end AtgCheck.Transfer.Interpolation
