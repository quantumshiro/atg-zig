import AtgCheck.AppGather
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Lemma A.2. A chain of arbitrary length pays a fixed endpoint cost.
The argument works in all characteristics, by triangularization over an
algebraic closure and preservation of prices under base extension. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


lemma Ket.extended {F : Type} [Field F] (P : Ket E C) (σ : K →+* F) :
    Obj.base σ (P.obj K) = P.obj F := by
  have e : (Raw.of P.lay (P.indicator K)).base σ = Raw.of P.lay (P.indicator F) := by
    refine congrArg (Raw.of P.lay) (funext fun t => ?_)
    change σ (P.indicator K t) = P.indicator F t
    unfold indicator
    split <;> simp
  rw [obj,← Raw.base_obj,e]
  rfl

variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)

open DiagonalPrice
open scoped Pointwise RealInnerProductSpace

include hp in
lemma layer_cost (n : ℕ) :
    p.width (Sum.elim (ends 0 (heightAt v n)) (sites x v n)) -
      p.width (ends 0 (heightAt v n)) ≤ W (insert 0 (univ.image x)) := by
  let a := ends 0 (heightAt v n)
  let S := univ.image a
  let T := insert (0:E) (univ.image x)
  have hs : S.Nonempty := univ_nonempty.image _
  have ht : T.Nonempty := insert_nonempty ..
  rw [width p hp,width p hp,sub_le_iff_le_add',← W_add hs ht]
  apply W_le_support (univ_nonempty.image _) (hs.add ht)
  intro g
  rw [support_add S T hs ht]
  apply sup'_le
  rintro _ h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have z : 0 ≤ support S hs g :=
    support_nonneg_of_zero_mem (show 0 ∈ S from mem_image_of_mem a (mem_univ false)) g
  cases i with
  | inl i =>
    exact le_add_of_le_of_nonneg (le_sup' (fun y => ⟪g,y⟫) (mem_image_of_mem a (mem_univ i)))
      (support_nonneg_of_zero_mem (mem_insert_self ..) _)
  | inr i =>
    change ⟪g,x i.2 + heightAt v i.1.val⟫ ≤ _
    rw [inner_add_right,add_comm]
    refine add_le_add ?_ (le_sup' (fun y => ⟪g,y⟫) (mem_insert_of_mem (mem_image_of_mem x (mem_univ i.2))))
    have high : ⟪g,heightAt v n⟫ ≤ support S hs g :=
      le_sup' (fun y => ⟪g,y⟫) (mem_image_of_mem a (mem_univ true))
    unfold heightAt at high ⊢
    rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right] at high ⊢
    rcases le_total ⟪g,v⟫ 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans z
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ i.1.isLt.le) h).trans high

variable [Fintype C]

include hp in
lemma bounded [Infinite K] [IsAlgClosed K] (n : ℕ) :
    (n+1:ℝ) * ‖v‖ * bits C + n * p ((symbols f sep x).obj K) ≤
      (n+1:ℝ) * p (((symbols f sep x).segment v).obj K) +
        (2 * ∑ i, ‖x i‖ * bits (A i)) + W (insert 0 (univ.image x)) * bits C := by
  have h := returned (track f sep x v n) 0 (heightAt v n) (sumLayers n) (sites x v n) p
    (split_total f sep x v n)
  rw [hp,dist_zero_left,show ‖heightAt v n‖ = (n+1:ℝ) * ‖v‖ by
    rw [heightAt,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (by positivity)]
    push_cast
    rfl,track,layers_price _ _ p hp] at h
  exact h.trans (add_le_add ((gather f sep x p hp v n).trans (add_le_add_left
    (chain_bound _ _ p hp (subtracts f sep x) n) _))
    (mul_le_mul_of_nonneg_right (layer_cost x p hp v n) (bits_nonneg _)))

include hp in
theorem closed_segment [Infinite K] [IsAlgClosed K] :
    p (((symbols f sep x).segment v).obj K) = p ((symbols f sep x).obj K) + ‖v‖ * bits C := by
  refine le_antisymm (Ket.upper _ p hp _) ?_
  by_contra! h
  let a := p ((symbols f sep x).obj K)
  let b := p (((symbols f sep x).segment v).obj K)
  let fee := (2 * ∑ i, ‖x i‖ * bits (A i)) + W (insert 0 (univ.image x)) * bits C
  have d : 0 < a + ‖v‖ * bits C - b := sub_pos.mpr h
  obtain ⟨n,high⟩ := exists_nat_gt ((fee + b) / (a + ‖v‖ * bits C - b))
  have e := (div_lt_iff₀ d).mp high
  dsimp [fee,a,b] at e
  linarith only [e,bounded f sep x p hp v n,mul_nonneg (norm_nonneg v) (bits_nonneg C)]

include hp in
theorem segment :
    p (((symbols f sep x).segment v).obj K) = p ((symbols f sep x).obj K) + ‖v‖ * bits C := by
  let σ := algebraMap K (AlgebraicClosure K)
  obtain ⟨q,e⟩ := extend_field σ p
  have hd := (extended_d σ p q e).trans hp
  rw [← e,← e,Ket.extended,Ket.extended]
  exact closed_segment _ _ _ _ hd _

end AtgCheck.Abelian
