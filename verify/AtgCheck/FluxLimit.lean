import AtgCheck.SelectFlux
import AtgCheck.DiscreteFlux

/-! Uniform approximation of limiting fees before the alphabets,
exceptional walls, or support of the tensor have been specified. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma tune (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ c*t ≤ ε := by
  have pos : 0 < |c|+1 := by positivity
  refine ⟨min 1 (ε / (|c|+1)),by positivity,min_le_left ..,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (show c ≤ |c|+1 by linarith [le_abs_self c]) (by positivity))
  exact (le_div_iff₀' pos).mp (min_le_right ..)

namespace Fan
variable [Fintype U] [Nonempty U] {B η : ℝ} (a : Fan U E B η)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype S] {μ : Measure E}

theorem uniform (ang : Angular E μ) (x : S → E) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (H : ℝ) (hn : 0 ≤ H), ∀ (n : ℕ) (w : U × S → ℝ),
      (∀ j, 0 ≤ w j) → (∀ j, w j ≤ R*n) →
      (∑ j, w j * (Plot.mk x a.pole H hn).gain j) ≤
        (∑ j, w j * a.fee μ x j) + ε*n := by
  obtain ⟨τ,hτ,_,limit⟩ := tune (Fintype.card (U × S) * R) he
  have all : ∀ᶠ H in atTop, ∀ j, ∀ hn : 0 ≤ H,
      (Plot.mk x a.pole H hn).gain j ≤ a.fee μ x j + τ :=
    eventually_all.mpr (fun j => a.marginal ang x j hτ)
  obtain ⟨H,fee,hn⟩ := (all.and (eventually_ge_atTop 0)).exists
  refine ⟨H,hn,fun n w pos load => ?_⟩
  calc
    _ ≤ ∑ j, (w j * a.fee μ x j + (R*n)*τ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (mul_le_mul_of_nonneg_left (fee j hn) (pos j)).trans
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (load j) hτ.le)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hs := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg n)
      exact add_le_add le_rfl (by linarith only [hs])

include a in
theorem bound (ang : Angular E μ) (x : S → E) (hx : ∀ s, ‖x s‖ ≤ B)
    (K : Type) [RCLike K] {m : Mode} (hm : Valid m) (R : ℝ) {e : ℝ} (he : 0 < e)
    (precision : μ.real Set.univ * 2 * R * B * η ≤ e) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀,
    ∀ (I : Type) [Fintype I] (D : I → Type)
      [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)],
      (∑ i, bits (D i)) ≤ R*n →
    ∀ (o : I → S) (b b' : Word D → K) [Nonempty (Codes b)],
      (∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1) →
    ∀ (walls : Finset E) (inc : E → Finset I),
      0 ∉ walls →
      (∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g) →
      (∀ g ∈ directions E walls, Function.Bijective
        (fun j : Function.support b => fun i : inc g => j.1 i)) →
    ∀ (h : ℕ), precisionCost m h ≤ δ*n → Near m (Q*n) h b b' →
    ∀ (c : ℝ), 0 ≤ c → Uniform (Finset.univ.image x) (tensorObj (legs D (x ∘ o)) b') c →
      let f := fun g => score D (x ∘ o) (inc g) g
      Integrable f μ ∧ (∫ g, f g ∂μ) ≤ c + 3*e*n := by
  obtain ⟨H,hH,limit⟩ := a.uniform ang x R he
  let p := Plot.mk x a.pole H hH
  obtain ⟨δ,hδ,Q,n₀,hq⟩ := p.discrete K m hm R e he
  refine ⟨δ,hδ,Q,n₀,?_⟩
  intro n hn I _ D _ _ load o b b' _ sign walls inc nw loc dec h fee near c pos cost f
  refine ⟨integrable_score ang nw D (x ∘ o) load (fun _ => hx _) a.radius inc loc,?_⟩
  by_cases hy : (directions E walls).Nonempty
  · obtain ⟨P,hP,cmp⟩ := a.compare ang x hx o b load walls nw hy inc loc dec
    have disc := hq n hn I D load o P b b' hP sign h fee near c pos cost
    have lim := limit n (fun j => bits (Part o P D j)) (fun _ => bits_nonneg _)
      (fun j => (part_limit o P j).trans load)
    have adjust := mul_le_mul_of_nonneg_right precision (Nat.cast_nonneg n)
    change bits (Codes b)*W a.poles - (∑ j, bits (Part o P D j)*(Plot.mk x a.pole H hH).gain j)
      ≤ c + e*n at disc
    unfold f
    linarith only [cmp,disc,lim,adjust]
  have zero : (∫ g, f g ∂μ) = 0 :=
    (integral_congr_ae (g := fun _ => (0:ℝ)) (by
      filter_upwards [typical ang nw] with g hg using (hy ⟨g,hg⟩).elim)).trans (integral_zero ..)
  rw [zero]
  positivity

end Fan
end AtgCheck.Flux
