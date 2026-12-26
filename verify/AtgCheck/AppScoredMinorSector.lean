import AtgCheck.AppScoredMinors

/-! At counts r and c the minor tensor is a complemented determinant
sector, up to a product of signs at individual input sites. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def minorKey (r c : Bounds I n) : Degree (Twice I) :=
  both (fun i => n - (r i).val) (lift c)

lemma minorCounts (r c : Bounds I n) (s : Sheet (Twice I) n) :
    degree (complement s) = minorKey r c ↔ degree s = both (lift r) (lift c) := by
  have h (i : I) : hammingWeight (1 - group s false i) = n - (r i).val ↔
      hammingWeight (group s false i) = (r i).val := by
    have := complement_size (group s false i)
    have := (r i).isLt
    omega
  rw [funext_iff,funext_iff]
  refine forall_congr' ?_
  rintro ⟨b,i⟩
  cases b
  · exact h i
  exact Iff.rfl

variable [Fintype I] [LinearOrder I] (A : Matrix I I K) (r c : Bounds I n)

def minorSector (s : Sheet (Twice I) n) :=
  if degree s = both (lift r) (lift c) then minorEntry A s else 0

def minorPhase (K : Type) [Field K] (r : Bounds I n) (s : Sheet (Twice I) n) :=
  phase K (((∑ i, staircase (1 - group s false i)) +
    upper fun i j => ((r i).val : Bit) * (↑n - (r j).val)) + invs (turns I (Fin n)))

lemma stair_split (s : Sheet (Twice I) n) (h : degree s = both (lift r) (lift c)) :
    staircase (1 - subsetBlock s false) = (∑ i, staircase (1 - group s false i)) +
      upper (fun i j => ((r i).val : Bit) * (↑n - (r j).val)) := by
  rw [staircase,upper_lex]
  congr 1
  refine ExteriorCost.upper_congr fun i j _ => ?_
  have t (i) : parity (group s false i) = (r i).val := by
    rw [← ExteriorCost.cast_hammingWeight]
    exact congrArg (Nat.cast (R := Bit)) (show hammingWeight (group s false i) = (r i).val
      from congrFun h (toLex (false,i)))
  change (∑ a, ∑ b, (1 - (1 - group s false i a)) * (1 - group s false j b)) = _
  rw [← t,← t]
  simp only [sub_sub_cancel,parity,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem minor_sector_eq (s : Sheet (Twice I) n) :
    sector (determinant (augment A)) (minorKey r c) (complement s) =
      minorSector A r c s * minorPhase K r s := by
  simp only [sector,minorSector,minorCounts]
  split
  · next h => rw [minor_laplace,stair_split r c s h]; rfl
  simp

variable (x : Twice I → E)

omit [Fintype I] [LinearOrder I] in
lemma local_complement : (slots x n).Local (slots x n) complement := by
  intro a s t e
  rintro ⟨b,i⟩ h
  cases b
  · exact congrArg ((1:Col n) - ·) (e _ h)
  exact e _ h

lemma pure_minor : (slots x n).Pure (minorPhase K r) := by
  let f (i : I) (s : Sheet (Twice I) n) := phase K (staircase (1 - group s false i))
  have g (i : I) : (slots x n).At (x (toLex (false,i))) (f i) := by
    intro s t h
    simp only [f,group,h (toLex (false,i)) rfl]
  unfold minorPhase
  simp only [phase_add,phase_sum]
  exact ((Layout.pure_prod (s := univ) fun i _ => (g i).pure).mul
    ((slots x n).pure_const _)).mul ((slots x n).pure_const _)

abbrev minorObject := tensorObj (slots x n) (minorSector A r c)

theorem minor_restriction :
    (object (determinant (augment A)) x n (minorKey r c)).Res (minorObject A r c x) := by
  refine res_mask (local_complement x) (pure_minor r x) ?_
  intro s
  rw [minor_sector_eq,mul_assoc]
  simp [minorPhase]

theorem minor_recover :
    (minorObject A r c x).Res (object (determinant (augment A)) x n (minorKey r c)) := by
  refine res_mask (local_complement x) ((pure_minor r x).pull (local_complement x)) ?_
  intro s
  simpa only [complement_inv s] using minor_sector_eq A r c (complement s)

end AtgCheck.Scored
