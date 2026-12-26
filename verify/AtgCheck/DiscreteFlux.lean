import AtgCheck.FluxLedger
import AtgCheck.HighBound

/-! Uniform price bound on a fixed finite set of poles. The thresholds
do not depend on the number of legs, their alphabets or the decoders. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}

namespace Plot
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype S] [Fintype U]
    (p : Plot S U E)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nonempty U]

theorem discrete (K : Type) [RCLike K] (m : Mode) (hm : Valid m) (R ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀,
    ∀ (I : Type) [Fintype I] (D : I → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)],
      (∑ i, bits (D i)) ≤ R*n →
    ∀ (o : I → S) (P : U → Finset I) (b b' : Word D → K) [Nonempty (Codes b)],
      Decodes P b → (∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1) →
    ∀ (h : ℕ), precisionCost m h ≤ δ*n → Near m (Q*n) h b b' →
    ∀ (M : ℝ), 0 ≤ M → Uniform p.base (tensorObj (legs D (p.x ∘ o)) b') M →
    bits (Codes b)*W p.V - (∑ j, bits (Part o P D j)*p.gain j) ≤ M + ε*n := by
  let u₀ : U := Classical.ofNonempty
  let count : ℝ := Fintype.card (U × S)
  have count_pos : 0 < count + 3 := by unfold count; positivity
  let e := ε / (count + 3)
  have he : 0 < e := div_pos hε count_pos
  have hw : 0 < W p.terminals + 1 := by have := W_nonneg p.terminals; positivity
  obtain ⟨C,n₁,inter⟩ := p.interpolate K u₀ hm R e he
  obtain ⟨B,n₂,make⟩ := Motion.copying.copy K E p.terminals R e he
  obtain ⟨A,hA⟩ := exists_nat_gt (Fintype.card U * R)
  obtain ⟨q,n₃,lower⟩ := High.estimate K m hm p.terminals (R+C+count*B) e he
  refine ⟨e / (W p.terminals + 1),div_pos he hw,q+A+C,max (max n₁ n₂) n₃,?_⟩
  intro n hn I _ D _ _ load o P b b' _ dec sign h fee near M pos uniform
  simp only [max_le_iff] at hn
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
  obtain ⟨r,ret,F,hF,close⟩ := inter n h₁ I D load o b b' M uniform (q+A) h near
  have guards (j : U × S) :
      Nonempty (Guard K (Part o P D j) p.terminals (p.cloud j.2) (p.outer j.1) (B*n) (e*n)) := by
    obtain ⟨t,g,L,_,_,spec⟩ := make n h₂ _ (p.cloud_nonempty j.2) (p.cloud_sub j.2)
      _ (p.outer_mem j.1) (Part o P D j) (Part o P D j)
      ((min_le_left ..).trans ((part_limit o P j).trans load)) id
    exact ⟨⟨t,g,L,spec⟩⟩
  let d : Decoder p o P b (B*n) (e*n) := ⟨r,fun j => (guards j).some⟩
  have len : bits (Rep U o D) ≤ ↑(A*n) := by
    rw [repeat_bits,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left load (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg _)
  rw [add_mul] at close
  have accurate := d.stable hm u₀ len close
  rw [d.exact_run dec sign] at accurate
  have size : d.out.load ≤ (R+C+count*B)*n := by
    apply d.out_load.trans
    rw [add_mul,add_mul,mul_assoc count]
    exact add_le_add (add_le_add load ret.2.2) le_rfl
  have upper := d.price u₀ sign hF
  have estimate := lower n h₃ _ (d.out_on ret.1) size _ h accurate _ (by
    have hx := p.pos
    have hv := W_nonneg p.V
    have hb := bits_nonneg (Codes b)
    have hr := charge_nonneg d.r
    have costs : 0 ≤ ∑ j, d.bill j := Finset.sum_nonneg fun j _ =>
      add_nonneg (add_nonneg (mul_nonneg (p.gain_nonneg j) (bits_nonneg _))
        (mul_nonneg he.le (Nat.cast_nonneg _))) (charge_nonneg _)
    positivity) upper
  rw [d.out_charge,d.total_bill] at estimate
  have hf := mul_le_mul_of_nonneg_left fee hw.le
  rw [← mul_assoc,mul_div_cancel₀ _ hw.ne'] at hf
  have eq : (count+3)*e = ε := mul_div_cancel₀ _ count_pos.ne'
  simp_rw [mul_comm (bits (Part o P D _))]
  unfold count at eq
  change _ ≤ _ + ε*n
  linarith only [estimate,hf,High.fee_nonneg m h,congrArg (· * (n:ℝ)) eq]

end Plot
end AtgCheck.Flux
