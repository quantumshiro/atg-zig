import AtgCheck.FluxRecovery

/-! Total load of all the auxiliary registers. The catalyst
charges are identical on both sides of the recovery inequality. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
variable [Fintype S] [Fintype U] [Nonempty U] [Fintype I] [∀ i, Fintype (D i)]
    [RCLike K]

namespace Decoder
variable {p : Plot S U E} {o : I → S} {P : U → Finset I}
    {b : Word D → K} [Nonempty (Codes b)] {cap err : ℝ}
    (d : Decoder p o P b cap err)

lemma out_charge :
    d.out.charge W = (p.H+1)*W p.V*bits (Codes b) + (d.r.charge W + d.bank.charge W) := by
  rw [out,Bundle.append_charge,Bundle.append_charge,Bundle.single_charge,p.outer_width]

omit [Nonempty U] [Nonempty (Codes b)] in
lemma tags_on : d.bank.On p.terminals :=
  Bundle.batch_on _ (fun j => (d.guard j).spec.returned.1)

lemma out_on (hr : d.r.On p.terminals) : d.out.On p.terminals :=
  (Bundle.single_on p.outer _ p.outer_mem).append (hr.append d.tags_on)

lemma out_load [∀ i, Nonempty (D i)] : d.out.load ≤ (∑ i, bits (D i)) + d.r.load + Fintype.card (U × S) * cap := by
  rw [out,Bundle.append_load,Bundle.append_load,Bundle.single_load,bank,Bundle.batch_load,
    ← add_assoc]
  have limit : ∑ j, (d.tags j).load ≤ ∑ _ : U × S, cap :=
    Finset.sum_le_sum (fun j _ => (d.guard j).spec.returned.2.2)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at limit
  exact add_le_add (add_le_add_left (codes_le b) _) limit

omit [Nonempty U] [Nonempty (Codes b)] in
lemma total_bill : ∑ j, d.bill j =
    (∑ j, p.gain j * bits (Part o P D j)) + Fintype.card (U × S) * err + d.bank.charge W := by
  simp only [bill,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    bank,Bundle.batch_charge]

end Decoder

variable [∀ i, Nonempty (D i)]
omit [Fintype U] [Nonempty U] in
lemma part_limit (o : I → S) (P : U → Finset I) (j : U × S) :
    bits (Part o P D j) ≤ ∑ i, bits (D i) := by
  apply le_trans (b := ∑ s, bits (Part o P D (j.1,s)))
  · exact Finset.single_le_sum (f := fun s => bits (Part o P D (j.1,s)))
      (fun _ _ => bits_nonneg _) (Finset.mem_univ j.2)
  rw [parts_bits]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bits_nonneg _)

end AtgCheck.Flux
