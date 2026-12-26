import AtgCheck.PortRoutes

/-! Restoring degree by splitting lanes into ports. An original bit
is copied to the successive segments on its route. -/
noncomputable section
namespace AtgCheck.Ports
open Finset
open scoped Classical

variable {I J H C R : Type}

structure Assignment (I J : Type) where
  origin : J → I
  first : I → J
  recover : Function.LeftInverse origin first

namespace Assignment

variable (m : Assignment I J)

def agrees (y : J → C) : Prop :=
  ∀ j, y (m.first (m.origin j)) = y j

lemma back (x : I → C) : (x ∘ m.origin) ∘ m.first = x := by
  ext i
  simp only [Function.comp_apply,m.recover i]

/-- A trace can be composed without expanding either table. -/
def join (n : Assignment J H) : Assignment I H where
  origin := m.origin ∘ n.origin
  first := n.first ∘ m.first
  recover i := by simp only [Function.comp_apply,n.recover _,m.recover _]

theorem check_join (n : Assignment J H) (z : H → C) :
    (m.join n).agrees z ↔ n.agrees z ∧ m.agrees (z ∘ n.first) := by
  simp only [agrees,join,Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun j => ?_,fun i => ?_⟩
    · have t := h (n.first (n.origin j))
      rw [n.recover] at t
      exact t.symm.trans (h j)
    · have t := h (n.first i)
      rw [n.recover] at t
      exact t
  · rintro ⟨h,g⟩ j
    exact (g _).trans (h _)

variable [Fintype I] [Fintype J] [Fintype C] [AddCommMonoid R]

/-- Every consistent setting occurs exactly once, even with arbitrary
signed vertex tables and with any external parameters fixed. -/
theorem contraction [DecidableEq I] [DecidableEq J] (F : (I → C) → R) :
    (∑ y : J → C, if m.agrees y then F (y ∘ m.first) else 0) = ∑ x, F x := by
  let push := fun x : I → C => x ∘ m.origin
  have inj : Function.Injective push := by
    intro x y h
    change x ∘ m.origin = y ∘ m.origin at h
    rw [← m.back x,← m.back y,h]
  have image : univ.filter (m.agrees (C:=C)) = univ.image push := by
    ext y
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨y ∘ m.first,mem_univ _,funext h⟩
    · rintro ⟨x,_,rfl⟩
      refine ⟨mem_univ _,fun j => ?_⟩
      simp only [push,Function.comp_apply,m.recover _]
  rw [← sum_filter,image,sum_image (inj.injOn)]
  exact sum_congr rfl fun x _ => congrArg F (m.back x)

end Assignment

variable [Fintype I] [Fintype J] [Fintype H]

structure Load (row : J → Finset I) (width length : ℕ) : Prop where
  size (j) : (row j).card ≤ width
  count (i) : (univ.filter fun j => i ∈ row j).card ≤ length

def squareCost {X : Type} [Fintype X] (w : X → ℝ) := ∑ i, w i ^ 2

def widths (w : I → ℝ) (row : J → Finset I) (j : J) := ∑ i ∈ row j, w i

omit [Fintype H] in
theorem bound (w : I → ℝ) (row : J → Finset I) {a b : ℕ}
    (h : Load row a b) :
    squareCost (widths w row) ≤ a * (b:ℝ) * squareCost w := by
  unfold squareCost widths
  have c (j) : (∑ i ∈ row j, w i)^2 ≤ (a:ℝ) *
      ∑ i, if i ∈ row j then w i ^ 2 else 0 := by
    rw [← sum_filter,show (univ.filter fun i => i ∈ row j) = row j by ext; simp]
    have q : (∑ i ∈ row j, w i)^2 ≤ ((row j).card:ℝ) * ∑ i ∈ row j, w i^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (row j) (fun _ => (1:ℝ)) w
    exact q.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.size j) (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum (s:=univ) (fun j _ => c j)).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.count i) (sq_nonneg _)

/-- The concatenated arcs and the two families of port ties are charged
separately. Multiplication by the position count cancels on both sides. -/
theorem restore (w : I → ℝ) (primary : J → Finset I) (ties : H → Finset I)
    {d c l : ℕ} (h : Load primary d 1) (t : Load ties (2*c) (2*l)) :
    squareCost (widths w primary) + squareCost (widths w ties) ≤
      (d+4*(c:ℝ)*l) * squareCost w := by
  have a := bound w primary h
  have b := bound w ties t
  push_cast at a b
  linear_combination a+b

end AtgCheck.Ports
