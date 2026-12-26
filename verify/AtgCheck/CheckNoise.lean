import AtgCheck.CheckIdeal

/-! Average pure signs and syndrome values just once, for the entire
small error. The signed sum preserves the divisible remainder. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

lemma bucket_grid {X Y S A : Type} [RCLike K] [Fintype X]
    {L : Layout S X} (f : X → Y → A) (s : A) (u : PureSigns K L ∅)
    {v : X → K} {d : ℕ} {j : ℤ} (h : ∀ x, Grid d j (v x)) (y : Y) :
    Grid d j (bucket f s u v y) := by
  refine Grid.sum fun i _ => ?_
  split
  · rcases u.sign i with e|e
    · rw [e,mul_one]; exact h i
    rw [e,mul_neg_one]; exact (h i).neg
  rw [zero_mul]
  exact Grid.zero


variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

variable [Fintype T] [Fintype D] [Fintype C] [RCLike K]

include a in
lemma count_bound : Fintype.card (Lines b T r) ≤ Fintype.card (Lines b C r) := by
  have size := Fintype.card_congr a.size.some
  rw [Fintype.card_sum] at size
  change Fintype.card (T → Fin r → Labels b) ≤ Fintype.card (C → Fin r → Labels b)
  rw [Fintype.card_fun,Fintype.card_fun (α := C)]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

lemma error_bound {q : ℕ} {v : ℝ} (hq : (q:ℝ) + bits (Outside b D r) ≤ v)
    {x : Tiles b T r → K} (h : fro x ≤ fro (stackY K b T r) * 2^(-v))
    (L : Layout E (Tiles b T r)) :
    ∃ (s : Lines b C r) (u : PureSigns K L ∅),
      ∀ y, ‖bucket a.syndrome s u x y‖ ≤ ((2:ℝ)^q)⁻¹ := by
  obtain ⟨s,u,est⟩ := bucket_best L a.syndrome x
  have num : fro (stackY K b T r) ^ 2 ≤ (Fintype.card (Lines b C r):ℝ) := by
    rw [stack_fro]
    exact Nat.cast_le.mpr (a.count_bound (r := r))
  let hY : ℝ := Fintype.card (Outside b D r)
  have nonneg : 0 ≤ hY := Nat.cast_nonneg _
  have ge : 1 ≤ hY := by unfold hY; exact_mod_cast Fintype.card_pos
  have avg : fro (bucket a.syndrome s u x) ≤ hY * (2:ℝ)^(-v) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Lines b C r):ℝ) by positivity)
    apply est.trans
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fro_nonneg _) h 2) nonneg)
    rw [mul_pow,mul_pow,mul_left_comm (Fintype.card (Lines b C r) : ℝ)]
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul (by nlinarith) num (sq_nonneg _) (sq_nonneg _)
  refine ⟨s,u,fun y => (coord_fro _ _).trans (avg.trans ?_)⟩
  unfold hY
  rw [← rpow_bits,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)


theorem contract {m : Mode} (hm : Valid m) {q h : ℕ} {v : ℝ}
    (hq : (q:ℝ) + bits (Outside b D r) ≤ v)
    {x : Tiles b T r → K} (good : Tight m v h (stackY K b T r) x)
    (L : Layout E (Tiles b T r)) :
    ∃ (s : Lines b C r) (u : PureSigns K L ∅),
      Near m q h (a.boundary s u) (bucket a.syndrome s u x) := by
  obtain ⟨l,small,rem⟩ := good
  obtain ⟨s,u,bound⟩ := a.error_bound hq small L
  refine ⟨s,u,?_⟩
  have eq : a.boundary s u - bucket a.syndrome s u x =
      bucket a.syndrome s u (stackY K b T r - x) := (bucket_sub ..).symm
  intro i
  rw [← Pi.sub_apply,eq]
  cases m with
  | none =>
    change stackY K b T r - x = l at rem
    rw [rem]
    exact bound _
  | some d =>
    simp only at rem
    refine ⟨_,bound i,bucket_grid _ _ _ rem.1 i,?_⟩
    rw [← Pi.sub_apply,← bucket_sub]
    refine (bucket_grid _ _ _ rem.2 i).weaken hm ?_
    apply le_trans _ (Int.ceil_mono (show (q:ℝ) ≤ v from
      (le_add_of_nonneg_right (bits_nonneg _)).trans hq))
    simp

end Tiling
end AtgCheck.Volume
