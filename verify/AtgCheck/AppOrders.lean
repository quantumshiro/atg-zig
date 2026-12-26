import AtgCheck.AppCut
import Mathlib.Data.Fin.Tuple.Sort
import AtgCheck.AppDigits

/-! Logarithmic projection sizes telescope along any order.
Ties may be resolved by the original index. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

variable [Fintype I]

def cost (S : Finset I) := Real.logb 2 (size f S)
def weight (o : I → ℕ) (i : I) := bits (Digit f o i)
def bill (o : I → ℕ) (u : I → ℝ) := ∑ i, weight f o i * u i

structure Orders (u : I → ℝ) (o : I → ℕ) : Prop where
  inj : Function.Injective o
  mono : ∀ i j, o i < o j → u j ≤ u i

def order (u : I → ℝ) (i : I) : ℕ :=
  let e := Fintype.equivFin I
  let g (k) := -u (e.symm k)
  ((Tuple.sort g).symm (e i)).val

lemma order_orders (u : I → ℝ) : Orders u (order u) := by
  let e := Fintype.equivFin I
  let g (k) := -u (e.symm k)
  refine ⟨Fin.val_injective.comp ((Tuple.sort g).symm.injective.comp e.injective),?_⟩
  intro i j h
  have a := Tuple.monotone_sort g
    (show (Tuple.sort g).symm (e i) ≤ (Tuple.sort g).symm (e j) from h.le)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,g,Equiv.symm_apply_apply, neg_le_neg_iff] using a

def greedy (u : I → ℝ) := bill f (order u) u
def above (u : I → ℝ) (t : ℝ) := univ.filter fun i => t < u i
def level (u : I → ℝ) (t : ℝ) := Real.logb 2 (cut f (above u t))

variable [Finite C]

lemma prefix_sum {S : Finset I} {o : I → ℕ} (inj : Function.Injective o) (h : Initial o S) :
    cost f S = ∑ j ∈ S, weight f o j := by
  unfold cost weight bits
  rw [prefix_product f o inj h,Nat.cast_prod,Real.logb_prod]
  intro i _
  let := inc_finite f (before o i) i
  exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := Digit f o i)).ne'

lemma total (sep : Separates f) {o : I → ℕ} (inj : Function.Injective o) :
    ∑ j, weight f o j = bits C := by
  rw [← prefix_sum f inj (initial_univ _),cost,size_full f sep,bits]

lemma step_weight (o : I → ℕ) (i : I) :
    weight f o i = cost f (insert i (before o i)) - cost f (before o i) := by
  let := inc_finite f (before o i) i
  have hi := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.card_pos (α := Digit f o i)).ne'
  have h := Nat.cast_ne_zero (R := ℝ) |>.mpr (size_pos f (before o i)).ne'
  rw [cost,cost,radix,Nat.cast_mul,Real.logb_mul h hi,add_sub_cancel_left]
  rfl

lemma log_cut (sep : Separates f) (S : Finset I) :
    Real.logb 2 (cut f S) + bits C = cost f S + cost f Sᶜ := by
  have c : 0 < cut f S :=
    Nat.card_pos (α := States (proj f S) (proj f Sᶜ))
  have nz {n : ℕ} (a : 0<n) : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne'
  rw [bits,cost,cost, ← Real.logb_mul (nz c) (nz Nat.card_pos),
      ← Real.logb_mul (nz (size_pos ..)) (nz (size_pos ..)),
      ← Nat.cast_mul,← Nat.cast_mul,cut_size f sep]

omit [Finite C] in
lemma above_initial {u : I → ℝ} {o : I → ℕ} (ord : Orders u o) (t : ℝ) :
    Initial o (above u t) := by
  intro i hi j hj
  exact mem_filter.mpr ⟨mem_univ j,lt_of_lt_of_le (mem_filter.mp hi).2
    (ord.mono _ _ ((before_mem _).mp hj))⟩

omit [Finite C] in
lemma below_initial {u : I → ℝ} {o : I → ℕ} (ord : Orders (-u) o) (t : ℝ) :
    Initial o (above u t)ᶜ := by
  intro i hi j hj
  simp only [above,mem_compl,mem_filter,mem_univ,true_and,not_lt] at hi ⊢
  have h := ord.mono _ _ ((before_mem _).mp hj)
  exact le_trans (neg_le_neg_iff.mp h) hi

lemma level_eq (sep : Separates f) {u : I → ℝ} {o p : I → ℕ}
    (ho : Orders u o) (hp : Orders (-u) p) (t : ℝ) :
    level f u t = ∑ i ∈ above u t, (weight f o i - weight f p i) := by
  have a := log_cut f sep (above u t)
  rw [prefix_sum f ho.inj (above_initial ho _), prefix_sum f hp.inj (below_initial hp _)] at a
  have b := sum_add_sum_compl (above u t) (weight f p)
  rw [total f sep hp.inj] at b
  rw [level,sum_sub_distrib]
  linarith only [a,b]

end AtgCheck.Abelian
