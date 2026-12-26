import AtgCheck.ShearList

/-! The greedy bit rule used by the integer implementation. A mask
is evaluated when its highest occupied bit is set. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {h : ℕ}
abbrev Sample (h : ℕ) := Bits (Fin h)
abbrev Test (h : ℕ) := Mask (Fin h)

def occupied (b : Test h) := univ.filter (fun i => b.val i ≠ 0)

lemma some_bit (b : Test h) : (occupied b).Nonempty := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp b.property
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩

def high (b : Test h) := (occupied b).max' (some_bit b)

lemma leading (b : Test h) : b.val (high b) = 1 := by
  have a := (mem_filter.mp ((occupied b).max'_mem (some_bit b))).2
  exact ((show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) _).resolve_left a

def lowerBits (x : Sample h) (i : Fin h) (j : Fin h) := if j < i then x j else 0

theorem split (x : Sample h) (b : Test h) :
    wave b.val x = wave b.val (lowerBits x (high b))*sign (x (high b)) := by
  have d : dot b.val x = dot b.val (lowerBits x (high b)) + x (high b) := by
    have a : x (high b) = ∑ i, if i=high b then x i else 0 := by simp
    rw [dot,dot,a,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy i (high b) with low|rfl|top
    · simp [lowerBits,low,low.ne]
    · simp [lowerBits,leading]
    · have z : b.val i = 0 := by
        by_contra nz
        exact top.not_ge (le_max' (occupied b) i (mem_filter.mpr ⟨mem_univ _,nz⟩))
      simp [z,top.ne']
  rw [wave,wave,d,sign_plus]

def bucket (w : Test h → ℝ) (i : Fin h) (x : Sample h) :=
  ∑ b ∈ univ.filter (fun b => high b = i), w b * wave b.val x

def greedy (w : Test h → ℝ) (i : Fin h) : ZMod 2 :=
  if 0 < bucket w i (fun j => if _hj : j < i then greedy w j else 0) then 1 else 0
termination_by i.val
decreasing_by exact _hj

theorem rule (w : Test h → ℝ) (i : Fin h) :
    greedy w i = if 0 < bucket w i (lowerBits (greedy w) i) then 1 else 0 := by
  rw [greedy]
  simp only [dite_eq_ite]
  rfl

theorem group_sign (w : Test h → ℝ) (i : Fin h) : bucket w i (greedy w) ≤ 0 := by
  have a : bucket w i (greedy w) = bucket w i (lowerBits (greedy w) i) * sign (greedy w i) := by
    rw [bucket,bucket,sum_mul]
    apply sum_congr rfl
    intro b hb
    rw [split (greedy w) b,(mem_filter.mp hb).2,mul_assoc]
  rw [a,rule]
  split
  · simp only [sign,one_ne_zero,↓reduceIte];linarith
  · simp only [sign,↓reduceIte];linarith

theorem nonpositive (w : Test h → ℝ) :
    (∑ b, w b * nonconstant b (greedy w)) ≤ 0 := by
  rw [← sum_fiberwise univ high]
  exact sum_nonpos (fun i _ => group_sign w i)

end AtgCheck.Walsh
