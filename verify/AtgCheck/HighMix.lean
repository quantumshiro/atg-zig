import AtgCheck.MixedRows

/-! High coordinates. The average over nonzero multipliers samples
without replacement. The omitted multiplier contributes a square. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

abbrev Scale (H : Type) [Zero H] := {a : H // a≠0}

instance [Zero V] [One V] [NeZero (1:V)] : Nonempty (Scale V) :=
  ⟨1,NeZero.ne _⟩

omit [Fintype H] in
def send (a : Scale H) (b x : H) := a.val*x+b

lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma marginal (m : H → ℝ) (x : H) :
    (𝔼 a : Scale H, 𝔼 b, m (send a b x)) = 𝔼 b, m b := by
  have h (a : Scale H) : (𝔼 b, m (send a b x)) = 𝔼 b, m b :=
    Fintype.expect_equiv (Equiv.addLeft (a.val*x)) _ _ (fun _ => rfl)
  simp only [h,Fintype.expect_const]

lemma center_full (m : H → ℝ) (cm : (𝔼 i, m i) = 0) {x y : H} (xy : x≠y) :
    (𝔼 a, 𝔼 b, m (a*x+b)*m (a*y+b)) = 0 := by
  have eq (a : H) : (𝔼 b, m (a*x+b)*m (a*y+b)) = 𝔼 b, m b*m (a*(y-x)+b) := by
    apply Fintype.expect_equiv (Equiv.addLeft (a*x))
    intro i
    change _ = m (a*x+i) * m (a*(y-x)+(a*x+i))
    rw [show a*(y-x)+(a*x+i) = a*y+i by ring]
  have row (b : H) : (𝔼 a, m (a*(y-x)+b)) = 0 := by
    rw [← cm]
    exact Fintype.expect_equiv ((Equiv.mulRight₀ (y-x) (sub_ne_zero.mpr xy.symm)).trans
      (Equiv.addRight b)) _ _ (fun _ => rfl)
  simp only [eq]
  rw [expect_comm]
  simp only [← mul_expect,row,mul_zero,Fintype.expect_const]

theorem distinct (m : H → ℝ) (cm : (𝔼 i, m i) = 0) {x y : H} (xy : x≠y) :
    (𝔼 a : Scale H, 𝔼 b, m (send a b x)*m (send a b y)) ≤ 0 := by
  let f (a : H) := 𝔼 b, m (a*x+b)*m (a*y+b)
  have z : (∑ a, f a) = 0 := by
    rw [← Fintype.card_mul_expect,show (𝔼 a, f a)=0 from center_full m cm xy,mul_zero]
  have b : 0 ≤ ∑ a : {a : H // ¬ a≠0}, f a.val := by
    apply sum_nonneg
    intro i _
    have i0 : i.val=0 := not_not.mp i.property
    simp only [f,i0,zero_mul,zero_add]
    exact expect_nonneg fun _ _ => mul_self_nonneg _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : H => a≠0)] at z
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonpos_of_nonpos_of_nonneg
    (show (∑ a : Scale H, f a.val) ≤ 0 by linarith) (by positivity)

end AtgCheck.Repack
