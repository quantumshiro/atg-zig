import AtgCheck.AppScoredLaplace

/-! The Laplace sign in one-based indices, and its local factorization
at fixed degrees of the two identity blocks. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

lemma upper_columns [Fintype I] [LinearOrder I] (u : Row I) :
    upper (fun _ j => u j) =
      ∑ j, ((univ.filter (· < j)).card : Bit) * u j := by
  simp only [upper,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma upper_count (n : ℕ) :
    upper (fun _ _ : Fin n => (1:Bit)) = n.choose 2 := by
  rw [upper_columns]
  have c (j : Fin n) : (univ.filter (· < j)).card = j.val := by
    rw [show univ.filter (· < j) = Iio j by ext; simp,Fin.card_Iio]
  simp only [c,mul_one,← Nat.cast_sum]
  rw [← @Finset.sum_range ℕ _ n fun i => i, sum_range_id, Nat.choose_two_right]

lemma stair_pairs [Fintype I] [LinearOrder I] (u : Row I) :
    upper (fun i j => u i * u j) = (hammingWeight u).choose 2 := by
  obtain ⟨e,p⟩ := picks_exists (R := Fin (hammingWeight u)) (s := u) (Fintype.card_fin _).symm
  simpa [upper_count] using p.pairs (fun _ _ => 1)

def indexSum [Fintype I] [LinearOrder I] (u : Row I) :=
  ∑ j, ((univ.filter (· < j)).card + 1) * (u j).val

theorem laplace_sign [Fintype I] [LinearOrder I] (u : Row I) :
    staircase u = (indexSum u:Bit) - ((hammingWeight u + 1).choose 2:ℕ) := by
  have a : staircase u + upper (fun i j => u i * u j) = upper (fun _ j => u j) := by
    rw [staircase,← ExteriorCost.upper_add]
    refine ExteriorCost.upper_congr fun _ _ _ => ?_
    ring
  have b : (indexSum u:Bit) = upper (fun _ j => u j) + parity u := by
    simp [indexSum,upper_columns,add_mul,sum_add_distrib,parity]
  rw [eq_sub_iff_add_eq,b,show (hammingWeight u + 1).choose 2 =
    (hammingWeight u).choose 1 + (hammingWeight u).choose 2 from Nat.choose_succ_succ _ 1,
    Nat.choose_one_right,Nat.cast_add,ExteriorCost.cast_hammingWeight,← stair_pairs,← a]
  ac_rfl

lemma upper_bool (f : Bool → Bool → Bit) : upper f = f false true := by
  simp [upper,sum_filter]

lemma stair_blocks (x y : Col n) :
    staircase (both x y) =
      staircase x + staircase y + ((n:Bit) - parity x) * parity y := by
  rw [staircase,upper_lex,Fintype.sum_bool,upper_bool]
  change staircase y + staircase x + (∑ i, ∑ j, (1 - x i) * y j) = _
  simp only [← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,parity,add_comm (staircase y)]

end AtgCheck.Scored
