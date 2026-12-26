import AtgCheck.S16Roots

/-! The divided difference separates the diagonal from the compact
set of distinct root pairs. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Polynomial
open scoped NNReal
namespace MonicChart

variable (C : MonicChart K₀ n m b) (σ : K₀ →+* ℂ)


def divided (a : Domain n) (x y : ℂ) :=
  ∑ k ∈ range (b+2), (C.specialized σ a).coeff k *
    ∑ i ∈ range k, x ^ i * y ^ (k-1-i)

lemma continuous_divided :
    Continuous (fun z : Domain n × ℂ × ℂ => C.divided σ z.1 z.2.1 z.2.2) := by
  unfold divided
  simp only [specialized,coeff_map]
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_entry σ _).comp continuous_fst).mul (by fun_prop)

theorem difference (a : Domain n) (x y : ℂ) :
    C.divided σ a x y * (x-y) =
      (C.specialized σ a).eval x - (C.specialized σ a).eval y := by
  have size : (C.specialized σ a).natDegree < b+2 := (C.degree_at σ a).trans_lt (by omega)
  rw [divided,eval_eq_sum_range' size,eval_eq_sum_range' size,sum_mul,←sum_sub_distrib]
  exact sum_congr rfl fun k _ => by rw [mul_assoc,geom_sum₂_mul,mul_sub]

theorem diagonal (a : Domain n) (x : ℂ) :
    C.divided σ a x x = (C.specialized σ a).derivative.eval x := by
  have supp : (C.specialized σ a).support ⊆ range (b+2) := fun i h =>
    mem_range.mpr ((le_natDegree_of_mem_supp i h).trans_lt ((C.degree_at σ a).trans_lt (by omega)))
  rw [derivative_eval,Polynomial.sum_eq_of_subset _ (by simp) supp,divided]
  exact sum_congr rfl fun k _ => by rw [geom_sum₂_self,mul_assoc]

theorem separation (p : Polydisc n) (regular : ∀ a, p.contains a → (C.specialized σ a).Separable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, p.contains a → ∀ x y : ℂ,
      (C.specialized σ a).eval x = 0 → (C.specialized σ a).eval y = 0 → x ≠ y → δ ≤ ‖x-y‖ := by
  obtain ⟨R,_,bound⟩ := C.bounded_roots σ p
  let s : Set (Domain n × ℂ × ℂ) :=
    ({a | p.contains a} ×ˢ (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)) ∩
    {z | (C.specialized σ z.1).eval z.2.1 = 0} ∩
    {z | (C.specialized σ z.1).eval z.2.2 = 0} ∩
    {z | C.divided σ z.1 z.2.1 z.2.2 = 0}
  have closed : IsCompact s := by
    have b := isCompact_closedBall (0:ℂ) R
    have h := (compact p).prod (b.prod b)
    have c : Continuous (fun z : Domain n × ℂ × ℂ => (C.specialized σ z.1).eval z.2.1) :=
      (C.continuous_root σ).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have d : Continuous (fun z : Domain n × ℂ × ℂ => (C.specialized σ z.1).eval z.2.2) :=
      (C.continuous_root σ).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact ((h.inter_right (isClosed_eq c continuous_const)).inter_right
      (isClosed_eq d continuous_const)).inter_right (isClosed_eq (C.continuous_divided σ)
        continuous_const)
  have positive (z) (hz : z ∈ s) : 0 < ‖z.2.1 - z.2.2‖ := by
    rcases z with ⟨a,x,y⟩
    rcases hz with ⟨⟨⟨⟨ha,_⟩,hx⟩,_⟩,de⟩
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro eq
    change x = y at eq
    change C.divided σ a x y = 0 at de
    rw [eq,diagonal] at de
    change (C.specialized σ a).eval x = 0 at hx
    rw [←eq] at de
    exact (regular a ha).eval₂_derivative_ne_zero (RingHom.id ℂ) hx de
  have exists_min : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ s, δ ≤ ‖z.2.1 - z.2.2‖ := by
    rcases s.eq_empty_or_nonempty with e|e
    · exact ⟨1,zero_lt_one,by simp [e]⟩
    obtain ⟨z,hz,r⟩ := closed.exists_isMinOn e
      (show Continuous (fun z : Domain n × ℂ × ℂ => ‖z.2.1 - z.2.2‖) by fun_prop).continuousOn
    exact ⟨_,positive _ hz,fun _ hu => r hu⟩
  obtain ⟨δ,hδ,h⟩ := exists_min
  refine ⟨δ,hδ,?_⟩
  intro a ha x y hx hy ne
  have e := C.difference σ a x y
  rw [hx,hy,sub_self] at e
  exact h (a,x,y) ⟨⟨⟨⟨ha,by simpa using bound a ha x hx,by simpa using bound a ha y hy⟩,
    hx⟩,hy⟩,(mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)⟩

end MonicChart
end AtgCheck.Transfer.Chart
