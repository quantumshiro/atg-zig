import Mathlib.LinearAlgebra.Matrix.Rank
import AtgCheck.AppState

/-! Theorem A.1. For every field and affine displacement the full
rectangular flattening factors through the set of shared states and
has an identity minor on that many rows and columns. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C L R : Type} [AddCommGroup C] [AddCommGroup L] [AddCommGroup R]
variable (l : C →+ L) (r : C →+ R)

variable (a : L) (b : R)
variable (K : Type) [Field K]

def table : Matrix L R K :=
  Matrix.of fun i j => if ∃ x : C, a+l x = i ∧ b+r x = j then 1 else 0

def first : Matrix L (States l r) K :=
  Matrix.of fun i s => if ∃ x : C, a+l x = i ∧ state l r x = s then 1 else 0

def last : Matrix (States l r) R K :=
  Matrix.of fun s j => if ∃ x : C, b+r x = j ∧ state l r x = s then 1 else 0

lemma factor [Fintype (States l r)] : table l r a b K = first l r a K * last l r b K := by
  ext i j
  simp only [table,first,last,Matrix.mul_apply,Matrix.of_apply]
  split
  · rename_i h
    obtain ⟨x,rfl,rfl⟩ := h
    rw [Fintype.sum_eq_single (state l r x), if_pos ⟨x,rfl,rfl⟩,if_pos ⟨x,rfl,rfl⟩,one_mul]
    intro s hs
    rw [if_neg,zero_mul]
    rintro ⟨y,e,rfl⟩
    exact hs (left_state l r (add_left_cancel e))
  rename_i h
  symm
  apply Fintype.sum_eq_zero
  intro s
  split
  · rename_i w
    obtain ⟨x,rfl,rfl⟩ := w
    rw [one_mul,if_neg]
    rintro ⟨y,rfl,e⟩
    obtain ⟨z,hz,kz⟩ := (join_iff l r x y).mp e.symm
    exact h ⟨z,by rw [hz],by rw [kz]⟩
  exact zero_mul _

theorem state_rank [Finite C] [Fintype R] :
    (table l r a b K).rank = Nat.card (States l r) := by
  let := Fintype.ofFinite (States l r)
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · rw [factor]
    exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)
  choose x hx using (QuotientAddGroup.mk'_surjective (l.ker ⊔ r.ker))
  let p (s) := a+l (x s)
  let q (s) := b+r (x s)
  have minor : (table l r a b K).submatrix p q = 1 := by
    ext i j
    simp only [table, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, p, q,
      add_right_inj, ← join_iff, state,hx]
  have bound := Matrix.rank_submatrix_le (table l r a b K) p q
  rw [minor,Matrix.rank_one] at bound
  exact bound

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, AddCommGroup (A i)]
variable (f : ∀ i, C →+ A i)

lemma joint (sep : Separates f) (S : Finset I) :
    Function.Injective fun x => (proj f S x,proj f Sᶜ x) := by
  intro x y e
  apply sep
  funext j
  by_cases h : j ∈ S
  · exact (proj_eq f).mp (congrArg Prod.fst e) j h
  exact (proj_eq f).mp (congrArg Prod.snd e) j (mem_compl.mpr h)

def cut (S : Finset I) := Nat.card (States (proj f S) (proj f Sᶜ))

theorem cut_size [Finite C] (sep : Separates f) (S : Finset I) :
    cut f S * Nat.card C = size f S * size f Sᶜ :=
  state_size _ _ (joint f sep S)

def sectionAt (offset : ∀ i, A i) (S : Finset I) := fun j : S => offset j.val

theorem cut_rank [Finite C] [∀ i, Fintype (A i)] (sep : Separates f)
    (offset : ∀ i, A i) (S : Finset I) :
    (table (proj f S) (proj f Sᶜ) (sectionAt offset S) (sectionAt offset Sᶜ) K).rank =
      size f S * size f Sᶜ / Nat.card C := by
  rw [state_rank,← cut_size f sep S,Nat.mul_div_cancel _ Nat.card_pos]
  rfl

end AtgCheck.Abelian
