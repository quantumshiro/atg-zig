import AtgCheck.AppScoredZonotope
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Occupation

/-! The rank-one sector at two inputs pairs complementary subsets.
Its sign can be read at one input. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}
open ExteriorCost.Occupation (States encode states_card encode_level encode_injective)

lemma determinant_blade [Fintype I] [LinearOrder I] (i : I) :
    determinant (ones K I) (ExteriorCost.blade i) = 1 := by
  let e : Unit → I := fun _ => i
  have p : Picks e (ExteriorCost.blade i) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun j => ?_⟩
    simp [ExteriorCost.blade,e,eq_comm]
  have he : StrictMono e := fun a b h => (h.ne (Subsingleton.elim a b)).elim
  rw [determinant_sorted _ p he,Matrix.det_unique]
  rfl

lemma one_pair (s : Row Bool) :
    determinant (ones K Bool) s = if 1 - s false = s true then 1 else 0 := by
  have e : hammingWeight s = 1 ↔ 1 - s false = s true := by
    rw [hammingWeight,Fintype.sum_bool]
    rcases ExteriorCost.cases_bit (s false) with a|a <;>
      rcases ExteriorCost.cases_bit (s true) with b|b <;> simp [a,b]
  split
  · next h =>
    obtain ⟨i,rfl⟩ := (ExteriorCost.hammingWeight_eq_one s).mp (e.mpr h)
    exact determinant_blade i
  next h =>
    exact not_ne_iff.mp fun g => h (e.mp (by simpa using determinant_size _ g))

abbrev Level (n : ℕ) := Fin (n+1)
abbrev Slice {n : ℕ} (a : Level n) := {x : Col n // hammingWeight x = a.val}

lemma slice_card (a : Level n) : Fintype.card (Slice a) = n.choose a.val := by
  let f (i : States a) : Slice a := ⟨encode i,congrArg Fin.val (encode_level i)⟩
  have h : Function.Bijective f := by
    refine ⟨fun _ _ e => encode_injective a (congrArg Subtype.val e),?_⟩
    rintro ⟨x,hx⟩
    let s := univ.filter fun i => x i = 1
    have g : s.card = a.val := by
      rw [← hx,← occupied,Fintype.card_subtype]
    refine ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,g⟩⟩,Subtype.ext ?_⟩
    funext i
    change (if i ∈ s then (1:Bit) else 0) = x i
    rcases ExteriorCost.cases_bit (x i) with b|b <;> simp [s,b]
  rw [← Fintype.card_congr (Equiv.ofBijective f h),states_card]

lemma slice_ne (a : Level n) : Nonempty (Slice a) :=
  Fintype.card_pos_iff.mp (by rw [slice_card]; exact Nat.choose_pos (Nat.le_of_lt_succ a.isLt))

lemma complement_size (x : Col n) : hammingWeight (1 - x) + hammingWeight x = n := by
  rw [hammingWeight,hammingWeight,← sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
  intro i _
  rcases ExteriorCost.cases_bit (x i) with h|h <;> simp [h]

def pair_key (a : Level n) := two (n - a.val) a.val
def orient (K : Type) [Field K] (x : Col n) := phase K (braid (two (1-x) x))

lemma pair_signed (s : Sheet Bool n) :
    signed (determinant (ones K Bool)) s =
      if 1 - s false = s true then orient K (s true) else 0 := by
  rw [signed]
  by_cases h : 1 - s false = s true
  · have all (a) : 1 - row s a false = row s a true := congrFun h a
    have e : two (1 - s true) (s true) = s := by
      funext i
      cases i <;> simp [← h]
    simp only [one_pair,if_pos (all _),prod_const_one,mul_one,if_pos h,orient,e]
  have t : ¬∀ a, 1 - row s a false = row s a true := fun g => h (funext g)
  obtain ⟨a,g⟩ := not_forall.mp t
  rw [if_neg h,prod_eq_zero (mem_univ a) (by rw [one_pair,if_neg g]),mul_zero]

lemma pair_degree (a : Level n) (x y : Slice a) : degree (two (1-x.val) y.val) = pair_key a := by
  funext i
  cases i
  · change hammingWeight (1 - x.val) = n - a.val
    have h := complement_size x.val
    rw [x.prop] at h
    omega
  exact y.prop

lemma pair_entry (a : Level n) (x y : Slice a) :
    sector (determinant (ones K Bool)) (pair_key a) (two (1-x.val) y.val) =
      wire (Slice a) K (x,y) * orient K y.val := by
  rw [sector,if_pos (pair_degree ..),pair_signed]
  simp [wire,ite_mul,Subtype.val_inj]

end AtgCheck.Scored
