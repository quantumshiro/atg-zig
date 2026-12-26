import AtgCheck.Tiling

/-! Counting exterior ports and independent parity checks. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable (b : Bundle E) (D : Type) [Fintype D] (r : ℕ)

lemma sum_ports (f : Leg b D r → ℝ) :
    ∑ i, f i = ∑ j, ∑ i : b.P j, ∑ d, ∑ k, f (⟨j,i⟩,d,k) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]

lemma sum_incoming (p : Pivot b) (f : Leg b D r → ℝ) :
    ∑ i ∈ incoming b D r p, f i =
      (∑ i, f i) - ∑ j, ∑ d, ∑ k, f (⟨j,p j⟩,d,k) := by
  rw [eq_sub_iff_add_eq,incoming,Finset.sum_filter,sum_ports,sum_ports,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p j))]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (p j))]
  simp only [ne_eq,not_true_eq_false,↓reduceIte,Finset.sum_const_zero,add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.mp hi).1]

lemma bits_input (p : Pivot b) :
    bits (In b D r p) = bits (Outside b D r) - Fintype.card D * r * bits (Labels b) := by
  rw [In,bits_pi,← Finset.sum_subtype _ (fun _ => Iff.rfl) (fun i => bits (Alpha b D r i)),
    sum_incoming,Outside,bits_pi]
  congr 1
  simp only [Alpha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Labels,bits_pi,mul_assoc,Finset.mul_sum]

lemma bits_out :
    bits (Outside b D r) = Fintype.card D * r * bits b.Index := by
  rw [Outside,bits_pi,sum_ports,b.bits_index]
  simp only [Alpha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma bits_lines : bits (Lines b D r) = Fintype.card D * r * bits (Labels b) := by
  simp only [Lines,bits_fun,Nat.card_eq_fintype_card,Fintype.card_fin,mul_assoc]

lemma size_equation [Fintype T] [Fintype C] (a : Tiling b T C D) (p : Pivot b) :
    Fintype.card (Lines b T r × Outside b D r) =
      Fintype.card (Lines b C r × In b D r p) := by
  have size := Fintype.card_congr a.size.some
  rw [Fintype.card_sum] at size
  suffices bits (Lines b T r × Outside b D r) = bits (Lines b C r × In b D r p) by
    apply Nat.cast_injective (R := ℝ)
    rw [← rpow_bits,← rpow_bits,this]
  rw [bits_prod,bits_prod,bits_lines,bits_lines,bits_input,← size,Nat.cast_add]
  ring

end AtgCheck.Volume
