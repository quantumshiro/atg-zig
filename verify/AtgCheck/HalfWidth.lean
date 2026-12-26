import AtgCheck.HalfTail

/-! The incoming ports are a permutation of the outgoing ports.
Double counting includes parallel arcs and zero-width padding. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
variable {P : Type} [Fintype P] {d : ℕ}

def arcEnergy (t : P × Fin d → ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (P × Fin d):ℝ)*∑ e, (t e)^2)

def nodeLoad (m : ℝ) (t : P × Fin d → ℝ) (π : Equiv.Perm (P × Fin d)) (i : P) :=
  m + (∑ u, t (i,u)) + ∑ u, t (π (i,u))

theorem totalLoad (t : P × Fin d → ℝ) (π : Equiv.Perm (P × Fin d)) :
    (∑ i, nodeLoad m t π i) = Fintype.card P*m + 2*∑ e, t e := by
  simp only [nodeLoad,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← Fintype.sum_prod_type t,← Fintype.sum_prod_type (fun e => t (π e)),
    Equiv.sum_comp π, two_mul, add_assoc]

theorem arcs (t : P × Fin d → ℝ) : (∑ e, t e) ≤ arcEnergy t := by
  have q : (∑ e, t e)^2 ≤ (Fintype.card (P × Fin d):ℝ)*∑ e, (t e)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) t
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt q)

theorem load_limit (t : P × Fin d → ℝ) (π : Equiv.Perm (P × Fin d)) :
    (∑ i, nodeLoad m t π i) ≤ Fintype.card P*m + 2*arcEnergy t := by
  rw [totalLoad]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (arcs t) (by norm_num))

omit [Fintype P] in
lemma nodeLoad_min {t : P × Fin d → ℝ} (π : Equiv.Perm (P × Fin d))
    (ht : ∀ e, 0≤t e) (i : P) : m≤nodeLoad m t π i := by
  unfold nodeLoad
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => ht _)) (sum_nonneg fun _ _ => ht _)

end AtgCheck.Halving
