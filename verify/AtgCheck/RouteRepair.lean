import AtgCheck.RouteLimit

/-! Rank preservation and column repairs of §17.3. A bad column can
contain a Laurent pole of any order. No limit is taken on such a
column before subtracting it. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}

namespace Event
variable [Fintype M]
variable {e : Event I M V X} {a : Matrix M X ℂ} {b : Matrix X M ℂ}
variable {es : Schedule I M V X} {m : Rules I M V X}
variable {D : Ports I M} {L : Layout Plane X}

def columns (A : Matrix M M ℂ) (bad : Finset M) : Matrix M M ℂ :=
  Matrix.of fun i j => if j ∈ bad then A i j else 0

lemma rank_columns (A : Matrix M M ℂ) (bad : Finset M) :
    (columns A bad).rank ≤ bad.card := by
  let U : Matrix M bad ℂ := Matrix.of fun i j => A i j.val
  let V : Matrix bad M ℂ := Matrix.of fun i j => if i.val = j then 1 else 0
  have factor : columns A bad = U * V := by
    ext i j
    rw [columns,Matrix.of_apply,Matrix.mul_apply]
    split
    next h =>
      rw [Fintype.sum_eq_single (⟨j,h⟩ : bad)]
      · simp [U,V]
      intro x neq
      have diff : x.val ≠ j := fun eq => neq (Subtype.ext eq)
      simp [V,diff]
    next h =>
      symm
      apply sum_eq_zero
      intro x _
      have diff : x.val ≠ j := by
        intro eq
        exact h (eq ▸ x.property)
      simp [V,diff]
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe bad))

lemma rank_sum (A K : Matrix M M ℂ) : (A+K).rank ≤ A.rank + K.rank := by
  obtain ⟨U,V,_,_,h,_,_⟩ := AtgCheck.Cut.factor A
  obtain ⟨P,Q,_,_,e,_,_⟩ := AtgCheck.Cut.factor K
  let R : Matrix M (Fin A.rank ⊕ Fin K.rank) ℂ :=
    Matrix.of fun i => Sum.elim (U i) (P i)
  let S : Matrix (Fin A.rank ⊕ Fin K.rank) M ℂ := Matrix.of (Sum.elim V Q)
  have factor : R*S = A+K := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
    change (∑ k, U i k * V k j) + (∑ k, P i k * Q k j) = _
    rw [← Matrix.mul_apply,← Matrix.mul_apply,h,e]
  rw [← factor]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (by simp))

namespace Basis

def stack (outer inner : Basis M) : Basis M where
  read := outer.read * inner.read
  write := inner.write * outer.write
  cancel := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc inner.read,inner.cancel,Matrix.one_mul,outer.cancel]
  invert := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc outer.write,outer.invert,Matrix.one_mul,inner.invert]

end Basis

lemma Preserves.mul {u v : Matrix M M ℂ} (h : e.Preserves u) (g : e.Preserves v) :
    e.Preserves (u*v) := by
  intro x i j ne
  by_contra diff
  apply ne
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases a : u i k = 0
  · rw [a,zero_mul]
  by_cases b : v k j = 0
  · rw [b,mul_zero]
  exact (diff ((h x i k a).trans (g x k j b))).elim

namespace Decode
variable (A B : Decode I M V X)

def stack : Decode I M V X where
  initial := A.initial.stack B.initial
  before e := (A.before e).stack (B.before e)
  after e := (A.after e).stack (B.after e)

lemma last_stack : (A.stack B).last es = (A.last es).stack (B.last es) := by
  cases es <;> rfl

variable {A B}

theorem Compatible.stack (h : A.Compatible es) (g : B.Compatible es) :
    (A.stack B).Compatible es := by
  induction es with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨a,c,p⟩ := h
    obtain ⟨b,d,q⟩ := g
    refine ⟨?_,c.mul d,ih p q⟩
    rw [last_stack]
    exact congrArg₂ Basis.stack a b

variable (A B)

lemma physical_stack : (A.stack B).physical m = B.physical (A.physical m) := by
  funext e
  simp only [physical,stack,Basis.stack,Matrix.mul_assoc]

lemma physical_add (m k : Rules I M V X) :
    A.physical (m+k) = A.physical m + A.physical k := by
  funext e
  simp only [physical,Pi.add_apply,Matrix.mul_add,Matrix.add_mul]

lemma rank (m : Rules I M V X) (e) : (A.physical m e).rank ≤ (m e).rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma rank_eq (m : Rules I M V X) (e) : (A.physical m e).rank = (m e).rank := by
  refine le_antisymm (A.rank m e) ?_
  have le : (A.logical (A.physical m) e).rank ≤ (A.physical m e).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [A.undo] at le
  exact le

theorem logical_limit {T : Type} {l : Filter T} {f : T → Rules I M V X}
    (h : Approaches es l f m) :
    Approaches es l (fun t => A.logical (f t)) (A.logical m) := by
  intro e he i j
  simp only [logical,Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ =>
    (tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (h e he a k)).mul tendsto_const_nhds

end Decode

end Event
end AtgCheck.Route
