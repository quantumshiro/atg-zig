import AtgCheck.ProbeBall

/-! The mean discrepancy under bounded overlap. Each demand is identified by its global index. Constants in the equality list cover catalysts, with no charge to overlap. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

structure Scope (I : Type) where
  X : Type
  D : Type
  E : Type
  [sites : Fintype X]
  [pairs : Fintype D]
  [links : Fintype E]
  ball : Ball X D E
  key : D → I ⊕ ℝ

namespace Scope
attribute [instance] sites pairs links
variable (B : Scope I) {x y : I → ℝ}

def values (x : I → ℝ) (j : B.D) := Sum.elim x id (B.key j)

def test (x : I → ℝ) := B.ball.discrepancy (B.values x)

def watches (i : I) := ∃ j, B.key j = Sum.inl i

variable [Laws]

lemma nn (x : I → ℝ) : 0 ≤ B.test x := B.ball.nonnegative _

lemma best (x : I → ℝ) : ∃ p, B.ball.Pass (B.values x) p (B.test x) :=
  B.ball.attained _

lemma lip_sq [Fintype I] (x y : I → ℝ) :
    (B.test x-B.test y)^2 ≤ ∑ i, if B.watches i then (x i - y i)^2 else 0 := by
  let f (i : I) := if B.watches i then (x i-y i)^2 else 0
  have z (i : I) : 0 ≤ f i := by unfold f;split <;> positivity
  let D := ∑ i, f i
  have hn : 0 ≤ D := sum_nonneg (fun i _ => z i)
  have h (j : B.D) : |B.values x j - B.values y j| ≤ √D := by
    unfold values
    rcases e : B.key j with i|c
    · have f₁ : f i = (x i-y i)^2 := if_pos (show B.watches i from ⟨j,e⟩)
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (f₁.symm.trans_le (single_le_sum (s:=univ) (f:=f) (fun i _ => z i) (mem_univ _))))
    · simp
  have v := B.ball.variation (Real.sqrt_nonneg D) h
  exact (sq_abs _).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) v 2).trans_eq (Real.sq_sqrt hn))

end Scope

namespace Survey
variable {J : Type} [Fintype J] (A : J → Scope I)

def total (x : I → ℝ) := ∑ j, (A j).test x

def overlap (i : I) := (univ.filter (fun j => (A j).watches i)).card

variable [Fintype I]
lemma incidence (f : I → ℝ) :
    (∑ j, ∑ i, if (A j).watches i then f i else 0) = ∑ i, (overlap A i : ℝ)*f i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

variable [Laws]
lemma oscillation {K : ℝ} (x y : I → ℝ) (bound : ∀ i, (overlap A i : ℝ) ≤ K) :
    (total A x-total A y)^2 ≤ (Fintype.card J:ℝ) * (K * ∑ i, (x i-y i)^2) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ))
    (fun j => (A j).test x-(A j).test y)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at c
  rw [total,total,← sum_sub_distrib]
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (sum_le_sum (s:=univ) fun j _ => (A j).lip_sq x y).trans ?_
  rw [incidence,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bound i) (sq_nonneg _)

theorem lipschitz {n K R : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (x y : I → ℝ)
    (bound : ∀ i, (overlap A i : ℝ) ≤ K) (roots : (Fintype.card J:ℝ) ≤ R*n) :
    |total A x/n-total A y/n| ≤ √(R*K) * √((∑ i, (x i-y i)^2)/n) := by
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans roots) hn
  apply le_of_sq_le_sq _ (by positivity)
  have hs : 0 ≤ ∑ i, (x i-y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [sq_abs,← sub_div,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg hs hn.le)]
  apply (div_le_div_of_nonneg_right (oscillation A x y bound) (sq_nonneg n)).trans
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right roots (mul_nonneg hK hs)) (sq_nonneg n)).trans
  exact le_of_eq (by field_simp)

end Survey

end AtgCheck.Probe
