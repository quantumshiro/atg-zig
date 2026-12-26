import AtgCheck.AppExterior
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Orientation of a minor via any enumeration of its occupied columns.
The parity correction counts inversions of that enumeration. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

structure Picks (e : R → I) (s : Row I) : Prop where
  inj : Function.Injective e
  hit (i : I) : s i = 1 ↔ ∃ r, e r = i

variable {e : R → I} {s : Row I}

lemma Picks.on (h : Picks e s) (r) : s (e r) = 1 := (h.hit _).mpr ⟨r,rfl⟩

def Picks.equiv (h : Picks e s) : R ≃ {i // s i = 1} :=
  Equiv.ofBijective (fun r => ⟨e r,h.on r⟩)
    ⟨fun _ _ t => h.inj (congrArg Subtype.val t),by
      rintro ⟨i,hi⟩
      obtain ⟨r,rfl⟩ := (h.hit i).mp hi
      exact ⟨r,rfl⟩⟩

lemma picks_exists [Fintype R] [Fintype I] (h : hammingWeight s = Fintype.card R) :
    ∃ e : R → I, Picks e s := by
  have eq : Fintype.card R = Fintype.card {i // s i = 1} := by
    rw [← h,Fintype.card_subtype,card_filter,hammingWeight]
    refine sum_congr rfl fun i _ => ?_
    rcases ExteriorCost.cases_bit (s i) with h|h <;> simp [h]
  let a := Fintype.equivOfCardEq eq
  refine ⟨fun r => (a r).val,Subtype.val_injective.comp a.injective,?_⟩
  intro i
  constructor
  · intro e
    exact ⟨a.symm ⟨i,e⟩,by simp⟩
  rintro ⟨r,rfl⟩
  exact (a r).prop

lemma Picks.sum [Fintype R] [Fintype I] (p : Picks e s)
    {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ i, (if s i = 1 then f i else 0) = ∑ r, f (e r) := by
  have h : univ.filter (fun i => s i = 1) = univ.image e := by ext; simp [p.hit]
  rw [← sum_filter,h,sum_image p.inj.injOn]

lemma Picks.card [Fintype R] [Fintype I] (p : Picks e s) :
    hammingWeight s = Fintype.card R := by
  rw [hammingWeight,← show ∑ _ : R, (1:ℕ) = Fintype.card R by simp,
    ← p.sum (fun _ => (1:ℕ))]
  refine sum_congr rfl fun i _ => ?_
  rcases ExteriorCost.cases_bit (s i) with h|h <;> simp [h]

def revBit [LinearOrder I] (e : R → I) (i j : R) : Bit := if e j < e i then 1 else 0
def invs [Fintype R] [LinearOrder R] [LinearOrder I] (e : R → I) := upper (revBit e)

def inversions [Fintype I] [LinearOrder I] [LinearOrder J] (f : I → J) (s : Row I) :=
  upper (fun i j => revBit f i j * (s i * s j))

lemma Picks.pairs [Fintype R] [Fintype I] [LinearOrder R] [LinearOrder I]
    (p : Picks e s) (w : I → I → Bit) :
    upper (fun i j => w i j * (s i * s j)) =
      upper (fun i j => if e i < e j then w (e i) (e j) else w (e j) (e i)) := by
  let z (i j : I) := if i < j then w i j else 0
  have eq : upper (fun i j => w i j * (s i * s j)) = ∑ i, ∑ j, z (e i) (e j) := by
    rw [← p.sum (fun i => ∑ j, z i (e j))]
    unfold upper
    refine sum_congr rfl fun i _ => ?_
    rw [← p.sum (z i),sum_filter]
    rcases ExteriorCost.cases_bit (s i) with h|h
    · simp [h]
    simp only [h,one_mul,if_true]
    refine sum_congr rfl fun j _ => ?_
    rcases ExteriorCost.cases_bit (s j) with d|d <;> simp [d,z]
  rw [eq,ExteriorCost.sum_triangles (fun i j => z (e i) (e j))]
  have d (i) : z (e i) (e i) = 0 := if_neg (lt_irrefl _)
  simp only [d,sum_const_zero,add_zero]
  refine ExteriorCost.upper_congr fun i j h => ?_
  rcases (p.inj.ne h.ne).lt_or_gt with e|e <;> simp [z,e,e.not_gt]

lemma Picks.compose [Fintype R] [Fintype I] [LinearOrder R] [LinearOrder I] [LinearOrder J]
    (p : Picks e s) {f : I → J} (inj : Function.Injective f) :
    invs (f ∘ e) = invs e + inversions f s := by
  rw [inversions,p.pairs,invs,invs,← ExteriorCost.upper_add]
  refine ExteriorCost.upper_congr fun i j h => ?_
  rcases (p.inj.ne h.ne).lt_or_gt with l|l
  · simp [revBit,l,l.not_gt]
  rcases (inj.ne l.ne).lt_or_gt with r|r <;>
    simp [revBit,l,l.not_gt,r,r.not_gt,ExteriorCost.bit_double]

lemma perm_bit_fin (σ : Equiv.Perm (Fin n)) :
    phase K (invs σ) = (σ.sign : ℤ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi,Units.coe_prod,Int.cast_prod,invs,upper,phase_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [phase_sum,Units.coe_prod,Int.cast_prod]
  have e : (univ.filter (i < ·)) = Ioi i := by ext; simp
  rw [e]
  refine prod_congr rfl fun j hj => ?_
  rcases (σ.injective.ne (mem_Ioi.mp hj).ne).lt_or_gt with l|l <;>
    simp [revBit,l,l.not_gt]

lemma perm_bit [Fintype R] [LinearOrder R] (σ : Equiv.Perm R) :
    phase K (invs σ) = (σ.sign : ℤ) := by
  let a := Fintype.orderIsoFinOfCardEq R rfl
  let τ : Equiv.Perm (Fin (Fintype.card R)) := (a.toEquiv.trans σ).trans a.toEquiv.symm
  have d : σ.sign = τ.sign := Equiv.Perm.sign_eq_sign_of_equiv σ τ a.toEquiv.symm (by simp [τ])
  rw [d,← perm_bit_fin]
  apply congrArg (phase K)
  unfold invs upper
  symm
  refine Fintype.sum_equiv a.toEquiv _ _ fun i => ?_
  simp only [sum_filter]
  refine Fintype.sum_equiv a.toEquiv _ _ fun j => ?_
  simp [revBit,τ]

end AtgCheck.Scored
