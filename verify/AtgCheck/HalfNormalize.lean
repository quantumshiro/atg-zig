import AtgCheck.HalfBudget

/-! Convert (10.5) into the three scalar hypotheses of the next
shared affine placement. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {J P Q : Type} [Fintype J] [Fintype P] [Fintype Q]
  {u : J × P → ℝ}

theorem Budget.transport (hu : Budget m D X u) (e : Q ≃ P) :
    Budget m D X (fun j : J × Q => u (j.1,e j.2)) := by
  have all (f : J × P → ℝ) :
      ∑ j : J × Q, f (j.1,e j.2) = ∑ i, f i := (Equiv.prodCongr (Equiv.refl J) e).sum_comp f
  refine ⟨fun _ => hu.minimum _, (all u).le.trans hu.total, fun j => ?_,?_⟩
  · rw [e.sum_comp (fun p => u (j,p))]
    exact hu.first j
  · rw [all (fun i => (u i)^2),size,Fintype.card_congr e]
    exact hu.second

theorem Budget.normalize [Nonempty J] [Nonempty P]
    (hu : Budget m D ((size J P:ℝ)*x) u) (hm : 0≤m) :
    (∀ j, 0 ≤ 𝔼 p, u (j,p)) ∧
    (∑ j, 𝔼 p, u (j,p)) ≤ Fintype.card J*x ∧
    (∀ j, (𝔼 p, u (j,p)) ≤ D*x) ∧
    (∑ j, 𝔼 p, (u (j,p))^2) ≤ Fintype.card J*(D*x)^2 := by
  have t := hu.total
  have b := hu.second
  rw [Fintype.sum_prod_type] at t b
  have a : 0<(Fintype.card J:ℝ) := by positivity
  have c : 0<(Fintype.card P:ℝ) := by positivity
  refine ⟨fun j => expect_nonneg fun p _ => hm.trans (hu.minimum (j,p)),?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ c
    rw [mul_sum]
    simp only [Fintype.card_mul_expect]
    rw [size,Nat.cast_mul] at t
    linarith only [t]
  · intro j
    apply le_of_mul_le_mul_left _ (mul_pos a c)
    rw [mul_assoc,Fintype.card_mul_expect]
    have f := hu.first j
    rw [size,Nat.cast_mul] at f
    linarith only [f]
  · apply le_of_mul_le_mul_left _ (mul_pos (mul_pos a c) c)
    rw [mul_assoc _ (Fintype.card P:ℝ) (∑ j, _),mul_sum (a:=(Fintype.card P:ℝ))]
    simp only [Fintype.card_mul_expect]
    rw [size,Nat.cast_mul] at b
    linarith only [b]

end AtgCheck.Halving
