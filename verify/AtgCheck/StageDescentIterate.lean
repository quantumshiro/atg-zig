import AtgCheck.StageDescentRecurrence

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Repeat Lemma 14.1. A single resulting stage works for every choice
of nonrail pins. Occupancy is tracked in bits inside each block. -/

structure Program (S D X : Type) where
  size : S → ℕ
  bits : S → ℕ
  value : S → D → X → ℝ

/-- Limits shared by the finitely many invocations. B is a denominator
exponent and d is a logarithmic term count. -/
structure Limits where
  E : ℕ
  B : ℕ
  d : ℕ
  L : ℕ

namespace Program
variable {S I X : Type} (s : Program S I X)

def Step (r : Rate) (p : Limits) (A n j : ℕ) (P : Price X) (u : ℝ) :=
  ∀ x, (s.size x:ℝ) ≤ Rate.startCap A n → s.bits x ≤ j*p.L → r.target A n < s.size x →
    ∃ y, (s.size y:ℝ) ≤ r.next A n (s.size x) ∧ s.bits y ≤ s.bits x+p.L ∧
      ∀ i, Nonempty (Change P u (1800*p.E) (1800*p.E) p.B (2^p.d) (s.value x i) (s.value y i))

variable {s} {r : Rate} {p : Limits} {A n j : ℕ} {P : Price X} {u : ℝ}

theorem Step.iterate (h : s.Step r p A n j P u) (small : r.q n ≤ 1/2)
    (room : 3*r.t n ≤ hp (r.ε/2) n) (steps : j ≤ 800*p.E)
    (x : S) (size : (s.size x:ℝ) ≤ Rate.startCap A n) (bits : s.bits x = 0)
    (m : ℕ) (hm : m ≤ j) :
    ∃ y, (s.size y:ℝ) ≤ Rate.startCap A n ∧ s.bits y ≤ m*p.L ∧
      ((s.size y:ℝ) ≤ r.target A n ∨ (s.size y:ℝ) ≤ r.cap A n m) ∧
      ∀ i, Nonempty (Change P u (1800*p.E) (1800*p.E-m) p.B (m*2^p.d)
        (s.value x i) (s.value y i)) := by
  induction m with
  | zero =>
    refine ⟨x,size, by simp [bits], Or.inr (size.trans (r.initial small)),fun i => ?_⟩
    rw [Nat.zero_mul]
    exact ⟨Change.clean P u p.B fun v => Close.exact _ _ _⟩
  | succ m ih =>
    obtain ⟨y,sy,by',cy,change⟩ := ih (by omega)
    have hm' : m*p.L ≤ (m+1)*p.L := by rw [Nat.succ_mul]; omega
    by_cases done : (s.size y:ℝ) ≤ r.target A n
    · refine ⟨y,sy,by'.trans hm',Or.inl done,fun i => ?_⟩
      obtain ⟨ch⟩ := change i
      exact ⟨ch.weaken le_rfl (by omega) le_rfl (Nat.mul_le_mul_right _ (by omega))⟩
    have more := lt_of_not_ge done
    obtain ⟨z,sz,bz,next⟩ := h y sy (by'.trans (Nat.mul_le_mul_right _ (by omega))) more
    have fy := (r.mono (cy.resolve_left done)).trans_eq (r.recurrence small)
    refine ⟨z,sz.trans ((r.shrink small room more.le).trans sy),
      bz.trans (by rw [Nat.succ_mul];omega),Or.inr (sz.trans fy),fun i => ?_⟩
    obtain ⟨ch⟩ := change i
    obtain ⟨f⟩ := next i
    rw [Nat.succ_mul m]
    exact ⟨(ch.weaken le_rfl (show 1800*p.E-(m+1)+1 ≤ _ by omega) le_rfl le_rfl).trans
      (f.weaken le_rfl (by omega) le_rfl le_rfl)⟩

theorem Step.stop (h : s.Step r p A n j P u) (small : r.q n ≤ 1/2)
    (room : 3*r.t n ≤ hp (r.ε/2) n) (steps : j ≤ 800*p.E)
    (hj : (A:ℝ) ≤ j*r.drop)
    (x : S) (size : (s.size x:ℝ) ≤ Rate.startCap A n) (bits : s.bits x = 0) :
    ∃ y, (s.size y:ℝ) ≤ r.target A n ∧ s.bits y ≤ j*p.L ∧
      ∀ i, Nonempty (Change P u (1000*p.E) (1000*p.E) p.B (2^(p.d+j))
        (s.value x i) (s.value y i)) := by
  obtain ⟨y,_,b,cy,c⟩ := h.iterate small room steps x size bits j le_rfl
  refine ⟨y,cy.elim id (fun hy => hy.trans (r.done small room hj)),b,fun i => ?_⟩
  obtain ⟨ch⟩ := c i
  refine ⟨ch.weaken (by omega) (by omega) le_rfl ?_⟩
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

end Program
end Series
end AtgCheck.StageDescent
