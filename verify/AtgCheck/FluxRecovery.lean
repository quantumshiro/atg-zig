import AtgCheck.FluxIdentity

/-! Stability and cost of the simultaneous recovery. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Fintype S] [Fintype U] [Nonempty U] [Fintype I] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (D i)] [RCLike K]

namespace Decoder
variable {p : Plot S U E} {o : I → S} {P : U → Finset I}
    {b : Word D → K} [Nonempty (Codes b)] {cap err : ℝ}
    (d : Decoder p o P b cap err)

omit [BorelSpace E] [∀ i, Nonempty (D i)] in
theorem stable {m : Mode} (hm : Valid m) {q h c : ℕ}
    (u₀ : U) {F G : Rep U o D × d.r.Index → K}
    (limit : bits (Rep U o D) ≤ c)
    (near : Near m (q+c) h F G) : Near m q h (d.run u₀ F) (d.run u₀ G) := by
  intro v
  simp only [run,← Finset.sum_sub_distrib,← mul_sub]
  refine Noise.linear hm (c := c) ?_ (fun w => near _)
  calc
    _ ≤ ∑ _ : Rep U o D, (1:ℝ) := by
      refine Finset.sum_le_sum fun w _ => ?_
      unfold weight
      split_ifs <;> simp
    _ ≤ 2^c := by
      have bound := (card_le_rpow_bits (Rep U o D)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) limit)
      simpa [Real.rpow_natCast] using bound

def factor (j : U × S) (v : d.State) : K := if d.check j v then 1 else 0

omit [BorelSpace E] [∀ i, Nonempty (D i)] in
lemma restrict (u₀ : U) (hb : ∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1)
    (F : Rep U o D × d.r.Index → K) :
    (tensorObj ((legs (Packet o D) p.z).prod d.r.layout) F *
      tensorObj d.board (fun v => ∏ j, d.factor j v)).Res
        (tensorObj d.out.layout (d.run u₀ F)) := by
  rw [← tensorObj_prod]
  let f (v : d.State) := ((v.2,d.idle v.1),v)
  let g (v : d.State) := b (d.code v.1 u₀).val
  have hf : d.board.Local (((legs (Packet o D) p.z).prod d.r.layout).prod d.board) f :=
    fun _ _ _ h => ⟨d.local_input _ h,h⟩
  have hg : d.board.At (p.outer u₀) g :=
    fun _ _ h => congrArg (fun x : Codes b => b x.val) (d.at_code u₀ _ _ h)
  let A (v : d.State) := ∏ j, d.factor j v
  have eq : d.run u₀ F = fun v => ∑ w, tmul F A (f (v,w)) * g (v,w) := by
    funext v
    refine Finset.sum_congr rfl fun w _ => ?_
    have ha : A (v,w) = if d.pass (v,w) then 1 else 0 := by
      unfold A factor pass
      rw [Finset.prod_boole]
      simp
    rw [d.weight_cast hb,tmul_apply]
    change _ = (F (w,d.idle v) * A (v,w)) * b (d.code v u₀).val
    rw [ha]
    split <;> simp [mul_comm]
  rw [eq]
  exact Layout.res_pull_contract (tmul F A) hf hg.pure

def bill (j : U × S) := p.gain j * bits (Part o P D j) + err + (d.tags j).charge W

lemma price (u₀ : U) (hb : ∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1)
    {F : Rep U o D × d.r.Index → K} {v : ℝ}
    (h : Cost W p.terminals (tensorObj ((legs (Packet o D) p.z).prod d.r.layout) F) v) :
    Cost W p.terminals (tensorObj d.out.layout (d.run u₀ F)) (v + ∑ j, d.bill j) := by
  intro π test
  have masks := Motion.point_product (L := d.board) (π := π) d.factor (v := d.bill)
    fun j => d.check_price j π test
  exact ((h π test).mul masks).res (d.restrict u₀ hb F)

end Decoder
end AtgCheck.Flux
