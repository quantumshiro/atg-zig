import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
import Mathlib.Tactic.Linarith

/-! An explicit version of the two-stage trimming certificate. It
identifies the three sums returned by modular.Table.trim. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence.Tensor.Robust
noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J]

def rectangle (T : Table I J X) (p b : ℕ) (x : X) : ℂ :=
  ∑ i, if T.a i > (p:ℝ) + b then 0 else
    ∑ j, if T.d j > (p:ℤ) then 0 else T.z i j x

def upper (T : Table I J X) (p b : ℕ) (x : X) : ℂ :=
  ∑ i, if T.a i > (p:ℝ) + b then 0 else
    ∑ j, if T.d j > (p:ℤ) then T.z i j x else 0

def lower (T : Table I J X) (p b : ℕ) (x : X) : ℂ :=
  ∑ i, if T.a i > (p:ℝ) + b then T.row i x else 0

theorem trim_exact (T : Table I J X) (p b : ℕ) (x : X) :
    T.total x = rectangle T p b x + upper T p b x + lower T p b x := by
  unfold rectangle upper lower Table.total
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · simp
  rw [add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by split <;> simp)

theorem trim_divisible (T : Table I J X) (p b : ℕ) (x : X) (hD : T.Divisible) :
    DivBy (upper T p b x) p := by
  apply DivBy.sum
  intro i _
  split
  · exact DivBy.zero _
  apply DivBy.sum
  intro j _
  split
  · exact (hD i j x).mono (by omega)
  · exact DivBy.zero _

theorem trim_small (T : Table I J X) (p b : ℕ) (x : X) (hA : T.Arch)
    (hb : Fintype.card I ≤ 2^b) : ‖lower T p b x‖ ≤ ((2:ℝ)^p)⁻¹ := by
  refine le_trans (norm_sum_le _ _) ?_
  let u := ((2:ℝ)^(p+b))⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hi (i : I) : ‖if T.a i > (p:ℝ) + b then T.row i x else 0‖ ≤ u := by
    split
    · apply (hA i x).trans
      unfold u
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    · simpa using hu
  apply (Finset.sum_le_sum fun i _ => hi i).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb :
    (Fintype.card I:ℝ) ≤ 2^b) hu)
  unfold u
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- When an even radix is used, all of the large error survives the
switch to binary. This proof uses no absolute bound on its magnitude. -/
theorem even_high (D : ℤ) (h : Even D) (k p : ℕ) (hp : p ≤ k) (a : ℤ) :
    DivBy (((D^k*a : ℤ):ℂ)) p := by
  obtain ⟨d,rfl⟩ := h
  have hd : DivBy ((((d+d)^k*a : ℤ):ℂ)) k := by
    refine ⟨d^k*a, ?_⟩
    rw [← two_mul, mul_pow, Int.cast_mul, Int.cast_mul, zpow_natCast]
    push_cast
    ring
  exact hd.mono (by omega)

end
end AtgCheck
