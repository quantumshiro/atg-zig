import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Midpoint
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing
import AtgCheck.AppRegisters

/-! Appendix B. The signed determinant sector on n colors.
A seed is a function of the selected columns in one color. The proof
of the finite-length bound works for an arbitrary nonzero seed. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def phase (K : Type) [Field K] (b : Bit) : K := if b = 0 then 1 else -1
@[simp] lemma phase_zero : phase K 0 = 1 := rfl
@[simp] lemma phase_one : phase K 1 = -1 := rfl
@[simp] lemma phase_ne (b) : phase K b ≠ 0 := by unfold phase; split <;> simp
lemma phase_add (b c) : phase K (b+c) = phase K b * phase K c := by
  rcases ExteriorCost.cases_bit b with rfl|rfl <;>
    rcases ExteriorCost.cases_bit c with rfl|rfl <;> simp [ExteriorCost.bit_double]
@[simp] lemma phase_sq (b) : phase K b * phase K b = 1 := by
  rw [← phase_add,ExteriorCost.bit_double,phase_zero]
lemma phase_sum (s : Finset I) (f : I → Bit) :
    phase K (∑ i ∈ s, f i) = ∏ i ∈ s, phase K (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

abbrev Seed (K I : Type) := Row I → K
abbrev Degree (I : Type) := I → ℕ
abbrev Bounds (I : Type) (n : ℕ) := I → Fin (n+1)

def degree (s : Sheet I n) : Degree I := fun i => hammingWeight (s i)

lemma degree_le (s : Sheet I n) (i : I) : degree s i ≤ n := by
  unfold degree hammingWeight
  simpa using sum_le_sum (s := univ) (f := fun a => (s i a).val) (g := fun _ => 1)
    (fun a _ => Nat.le_of_lt_succ (s i a).val_lt)

def asBounds (s : Sheet I n) : Bounds I n := fun i => ⟨degree s i,Nat.lt_succ_of_le (degree_le s i)⟩

def lift (b : Bounds I n) : Degree I := fun i => (b i).val
@[simp] lemma lift_asBounds (s : Sheet I n) : lift (asBounds s) = degree s := rfl

def slots (x : I → E) (n : ℕ) := Layout.pi (fun i => Layout.atom (x i) (Col n))
lemma read_slot (x : I → E) (a : E) (s t : Sheet I n) :
    (slots x n).rel a s t ↔ ∀ i, a = x i → s i = t i := Iff.rfl

variable [Fintype I]

lemma slots_supp (x : I → E) (n : ℕ) :
    (slots x n).supp ⊆ (univ.image x : Finset E) :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))

def score (t : I → ℝ) (k : Degree I) := ∑ i, t i * k i
lemma score_add (t : I → ℝ) (k l : Degree I) :
    score t (k+l) = score t k + score t l := by
  simp [score,mul_add,sum_add_distrib]

variable [LinearOrder I] (u : Seed K I)

def signed (s : Sheet I n) := phase K (braid s) * ∏ a, u (row s a)
def sector (k : Degree I) (s : Sheet I n) := if degree s = k then signed u s else 0
abbrev object (x : I → E) (n : ℕ) (k : Degree I) := tensorObj (slots x n) (sector u k)
def Live (n : ℕ) (k : Degree I) := (sector u k : Sheet I n → K) ≠ 0

lemma signed_ne (s : Sheet I n) : signed u s ≠ 0 ↔ ∀ a, u (row s a) ≠ 0 := by
  simp [signed,prod_eq_zero_iff]

lemma sector_ne (k : Degree I) (s : Sheet I n) :
    sector u k s ≠ 0 ↔ degree s = k ∧ ∀ a, u (row s a) ≠ 0 := by
  simp [sector,signed_ne]

lemma live_iff (n : ℕ) (k : Degree I) :
    Live u n k ↔ ∃ s : Sheet I n, degree s = k ∧ ∀ a, u (row s a) ≠ 0 := by
  simp only [Live,Function.ne_iff,Pi.zero_apply,sector_ne]

lemma live_object (x : I → E) (n : ℕ) (k : Degree I) :
    object u x n k ≠ 0 ↔ Live u n k := tensorObj_ne

lemma live_bound {k : Degree I} (h : Live u n k) : ∃ b : Bounds I n, lift b = k := by
  obtain ⟨s,rfl,_⟩ := (live_iff ..).mp h
  exact ⟨asBounds s,rfl⟩

def tables (n : ℕ) := univ.filter fun b : Bounds I n => Live u n (lift b)

lemma tables_ne (hu : u ≠ 0) (n : ℕ) : (tables u n).Nonempty := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hu
  let s : Sheet I n := fun i _ => w i
  exact ⟨asBounds s,mem_filter.mpr ⟨mem_univ _,(live_iff ..).mpr ⟨s,rfl,fun _ => hw⟩⟩⟩

variable (p : Price K E) (x : I → E) (t : I → ℝ)

def value (n : ℕ) (k : Degree I) :=
  Real.log 2 * p (object u x n k) + score t k

def maximum (n : ℕ) :=
  if h : (tables u n).Nonempty then
    (tables u n).sup' h (fun b => value u p x t n (lift b)) else 0

lemma best (hu : u ≠ 0) (n : ℕ) :
    ∃ k, Live u n k ∧ maximum u p x t n = value u p x t n k := by
  obtain ⟨b,hb,e⟩ := exists_mem_eq_sup' (tables_ne u hu n) (fun b => value u p x t n (lift b))
  exact ⟨lift b,(mem_filter.mp hb).2,(dif_pos (tables_ne u hu n)).trans e⟩

lemma le_maximum {k : Degree I} (h : Live u n k) : value u p x t n k ≤ maximum u p x t n := by
  obtain ⟨b,rfl⟩ := live_bound u h
  have mem : b ∈ tables u n := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [maximum,dif_pos (show (tables u n).Nonempty from ⟨b,mem⟩)]
  exact le_sup' (fun b => value u p x t n (lift b)) mem

end AtgCheck.Scored
