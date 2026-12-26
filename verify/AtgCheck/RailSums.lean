import AtgCheck.Coordinate

/-! Summing the accepted pairs in Section 15. The index types are
not deduplicated. Width is paid once, after the common rail layout
has been restored, even if many pairs give identical data. -/
noncomputable section
namespace AtgCheck.Rail
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {K X I J : Type} [RCLike K] [Fintype I] [Fintype J]
variable {n B : ℕ}

lemma radix : Valid (some 2) := by norm_num [Valid]

lemma norm_budget {a b : ℕ} {f : I → K}
    (card : Fintype.card I ≤ 2^a) (small : ∀ i, ‖f i‖ ≤ ((2:ℝ)^(a+b))⁻¹) :
    ‖∑ i, f i‖ ≤ ((2:ℝ)^b)⁻¹ := by
  refine (norm_sum_le_of_le _ (fun i _ => small i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have le : (Fintype.card I:ℝ) ≤ 2^a := by exact_mod_cast card
  apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ((2:ℝ)^(a+b))⁻¹)).trans
  rw [pow_add,mul_inv]
  field_simp
  exact le_rfl

def weighted (j : I → ℤ) (t : I → X → K) : X → K :=
  ∑ i, fun x => t i x * (2:K)^(j i)

lemma grid {j : I → ℤ} {t : I → X → K} {q : ℤ}
    (h : ∀ i x, Grid 2 q (t i x)) (r : ∀ i, -(100*n:ℤ) ≤ j i) (x : X) :
    Grid 2 (q - 100*n) (weighted j t x) := by
  rw [weighted,Finset.sum_apply]
  apply Grid.sum
  intro i _
  have z : Grid 2 (j i) ((2:K)^(j i)) := by simpa using (Grid.zpow (K:=K) (d:=2) (a:=j i))
  exact ((h i x).mul z radix).weaken radix (by have := r i; omega)

lemma accuracy {j : I → ℤ} {t : I → X → K}
    (card : Fintype.card I ≤ 2^(800*n)) (r : ∀ i, j i ≤ 100*n)
    (l : ∀ i x, ‖t i x‖ ≤ ((2:ℝ)^(1000*n))⁻¹) (x : X) :
    ‖weighted j t x‖ ≤ ((2:ℝ)^(100*n))⁻¹ := by
  rw [weighted,Finset.sum_apply]
  apply norm_budget card
  intro i
  rw [norm_mul,norm_zpow,show ‖(2:K)‖ = (2:ℝ) by norm_num]
  have s : (2:ℝ)^(j i) ≤ 2^(100*n) := by
    rw [← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num)
    push_cast
    exact r i
  refine (mul_le_mul (l i x) s (by positivity) (by positivity)).trans ?_
  rw [show 1000*n = (800*n+100*n)+100*n by omega,pow_add (2:ℝ) (800*n+100*n)]
  field_simp
  exact le_rfl

structure Batch (n B : ℕ) (j : I → ℤ) (t u c g l : I → X → K) : Prop where
  card : Fintype.card I ≤ 2^(800*n)
  shifts : ∀ i, |j i| ≤ (100*n:ℤ)
  eq : ∀ i x, t i x - u i x = c i x + g i x + l i x
  height : ∀ i x, Grid 2 (-(B:ℤ)) (c i x)
  high : ∀ i x, Grid 2 (1000*n:ℤ) (g i x)
  low : ∀ i x, ‖l i x‖ ≤ ((2:ℝ)^(1000*n))⁻¹

variable {j : I → ℤ} {t u c g l : I → X → K}

theorem Batch.split (h : Batch n B j t u c g l) (x : X) :
    weighted j t x - weighted j u x = weighted j c x + weighted j g x + weighted j l x ∧
    Grid 2 (-((B+100*n:ℕ):ℤ)) (weighted j c x) ∧
    Grid 2 (100*n:ℤ) (weighted j g x) ∧
    ‖weighted j l x‖ ≤ ((2:ℝ)^(100*n))⁻¹ := by
  have lo (i : I) := (abs_le.mp (h.shifts i)).1
  refine ⟨?_,(grid h.height lo x).weaken radix (by omega),
    (grid h.high lo x).weaken radix (by omega),
    accuracy h.card (fun i => (abs_le.mp (h.shifts i)).2) h.low x⟩
  simp only [weighted,Finset.sum_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul,h.eq,add_mul,add_mul]

end AtgCheck.Rail
