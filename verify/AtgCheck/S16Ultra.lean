import AtgCheck.S16ArchSpecialize

/-! Local estimates including the prime two. The ultrametric
telescoping estimate has no term count loss. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Prime
variable {R J : Type} [NormedField R] [IsUltrametricDist R]
variable {p : ℕ} {v : FinPlace K} {s : Finset (FinPlace K)}


lemma ultra {x y : R} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) : ‖x+y‖ ≤ A :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma minus {x y : R} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) : ‖x-y‖ ≤ A := by
  rw [sub_eq_add_neg]
  exact ultra hx (by simpa using hy)

lemma triangle {x y z : R} (hx : ‖x-y‖ ≤ A) (hy : ‖y-z‖ ≤ A) : ‖x-z‖ ≤ A := by
  simpa only [sub_add_sub_cancel] using ultra hx hy

lemma add_many {x : J → R} {s : Finset J} (h : 0 ≤ A) (hx : ∀ i ∈ s, ‖x i‖ ≤ A) :
    ‖∑ i ∈ s, x i‖ ≤ A := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ultra (hx i (mem_insert_self ..)) (ih fun j hj => hx j (mem_insert_of_mem hj))

lemma prod_error {x y : J → R} (h : 1 ≤ A)
    (hx : ∀ i, ‖x i‖ ≤ A) (hy : ∀ i, ‖y i‖ ≤ A) (err : ∀ i, ‖x i - y i‖ ≤ e)
    (he : 0 ≤ e) (s : Finset J) :
    ‖(∏ i ∈ s, x i) - (∏ i ∈ s, y i)‖ ≤ e * A^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.add_sub_cancel]
    by_cases empty : s = ∅
    · simpa [empty] using err i
    have a := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    rw [show ∀ a b c d : R, a*b-c*d = (a-c)*b+c*(b-d) by intros;ring]
    apply ultra
    · rw [norm_mul,norm_prod]
      exact mul_le_mul (err i) ((prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => hx i)).trans_eq (prod_const _)) (by positivity) he
    rw [norm_mul]
    apply (mul_le_mul (hy i) ih (norm_nonneg _) (by positivity)).trans_eq
    rw [←mul_assoc,mul_comm A,mul_assoc,←pow_succ',Nat.sub_add_cancel a]

theorem two (v : FinPlace K) : (2:ℝ)⁻¹ ≤ v.abv 2 := by
  by_cases h : v.resPrime.val = 2
  · simpa [h] using v.abv_resPrime.ge
  have odd := v.resPrime.property.odd_of_ne_two h
  obtain ⟨c,hc⟩ := odd
  have eq : (1:K) = v.resPrime.val + -(2*c:K) := by rw [hc]; push_cast; ring
  have le := v.isNonarchimedean (v.resPrime.val:K) (-(2*c:K))
  rw [←eq,map_one,v.abv.map_neg,map_mul] at le
  have small := v.abv_resPrime_lt_one
  have b := le_max_iff.mp le |>.resolve_left (not_le.mpr small)
  have e : v.abv c ≤ 1 := by simpa using v.isNonarchimedean.apply_intCast_le_one (n:=c)
  exact (by norm_num : (2:ℝ)⁻¹ ≤ 1).trans
    (b.trans (mul_le_of_le_one_right (v.abv.nonneg _) e))

lemma dyadic (v : FinPlace K) (q : ℕ) : (2:ℝ)^(-(q:ℝ)) ≤ v.abv (2^q) := by
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,←inv_pow,map_pow]
  exact pow_le_pow_left₀ (by norm_num) (two v) q

end Prime
end AtgCheck.Transfer
