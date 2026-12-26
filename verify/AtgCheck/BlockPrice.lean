import AtgCheck.SignedOperator

/-! Compose the bounds of individual blocks using one joint law.
Different branch choices can use different input configurations. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace


lemma point_product {I X K E : Type} [Fintype I] [Finite X] [Field K]
    {L : Layout E X} {π : Price K E} (f : I → X → K) {v : I → ℝ}
    (h : ∀ i, Fits π (tensorObj L (f i)) (v i)) :
    Fits π (tensorObj L (fun x => ∏ i, f i x)) (∑ i, v i) := by
  apply (Fits.prod h).res
  rw [← tensorObj_pi (D := fun _ => X) (fun _ => L) f]
  exact res_pull (f := fun x _ => x) (fun _ _ _ h _ => h) fun _ => rfl

lemma marginal {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hm : ∀ e, 0 ≤ μ e)
    (one : ∑ e, μ e = 1) (x : Ω → Bool) :
    let t := ∑ e, if x e then μ e else 0
    0 ≤ t ∧ t ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => by split <;> simp [hm],?_⟩
  rw [← one]
  exact Finset.sum_le_sum fun e _ => by split <;> simp [hm]

lemma mean {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (one : ∑ e, μ e = 1)
    (x : Ω → Bool) (r w A B : ℝ) :
    let t := ∑ e, if x e then μ e else 0
    ∑ e, μ e * (r * (w + if x e then B else A)) =
      r * (w + ((1-t)*A + t*B)) := by
  let u (e) := if x e then μ e else 0
  calc
    _ = ∑ e, r * (μ e * w + ((μ e - u e)*A + u e*B)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold u
      split <;> ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
        ← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,one,one_mul]

namespace Chunks
variable {I P E K Ω : Type} {D : I → Type}
    (c : Chunks D P) (g : Gate P) (a b : I → E)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K]
    {s : Finset E} {p : Price K E}

lemma segment {u v : E} (hu : u ∈ s) (hv : v ∈ s) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hz : (1-t) • u + t • v ∈ s) (hp : ShortOn s p) :
    Gate.Segment p u v ((1-t) • u + t • v) t := by
  rw [← AffineMap.lineMap_apply_module] at hz ⊢
  refine ⟨ht.1,ht.2,hp _ hu _ hv,(hp _ hu _ hz).trans ?_,(hp _ hv _ hz).trans ?_⟩
  · rw [dist_left_lineMap,Real.norm_of_nonneg ht.1,mul_comm]
  rw [dist_right_lineMap,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),mul_comm]

variable [Fintype I] [∀ i, Fintype (D i)] [Fintype Ω]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma price {δ : ℝ} (positive : 0 ≤ δ)
    (good : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : g.Alt, g.Balanced k t δ)
    (choice : Ω → I → Bool) {μ : Ω → ℝ} (hm : ∀ e, 0 ≤ μ e) (one : ∑ e, μ e = 1)
    (k : c.B → g.Alt) :
    let t i := ∑ e, if choice e i then μ e else 0
    let z i := (1-t i) • a i + t i • b i
    let loc e i := if choice e i then b i else a i
    let M := (legs D z).prod (c.tags g a b).layout
    (∀ i, a i ∈ s ∧ b i ∈ s ∧ z i ∈ s) →
    ∃ B : Ω → ℝ,
      (∑ e, μ e * B e) ≤ (c.tags g a b).charge W + Fintype.card c.B * (Metric.diam (s:Set E)*δ) ∧
      ∀ p : Price K E, Test s p → ∀ e, Fits p
        (tensorObj (M.prod (legs D (loc e))) (fun i => (c.kernel g a b k i.1 i.2 : K))) (B e) := by
  intro t z loc M places
  have limits (i) : 0 ≤ t i ∧ t i ≤ 1 := marginal hm one (fun e => choice e i)
  choose A B avg leftB rightB using fun j =>
    good (t (c.owner j)) (limits _).1 (limits _).2 (k j)
  let d j := dist (a (c.owner j)) (b (c.owner j))
  let bill (e : Ω) j := d j * (bits g.Reg + if choice e (c.owner j) then B j else A j)
  refine ⟨fun e => ∑ j, bill e j,?_,?_⟩
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,tag_price]
    have expansion (u : ℝ) : Fintype.card c.B * u = ∑ _ : c.B, u := by simp
    rw [expansion,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold bill
    rw [mean one (fun e => choice e (c.owner j))]
    change d j * (bits g.Reg + ((1-t (c.owner j))*A j + t (c.owner j)*B j)) ≤ _
    rw [mul_add]
    have d_le : d j ≤ Metric.diam (s:Set E) := Metric.dist_le_diam_of_mem
      s.finite_toSet.isBounded (places _).1 (places _).2.1
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (avg j) dist_nonneg).trans
      (mul_le_mul_of_nonneg_right d_le positive))
  intro π hp e
  simp only [kernel,Int.cast_prod]
  apply point_product
  intro j
  have seg := segment (places (c.owner j)).1 (places _).2.1 (limits _) (places _).2.2 hp.short
  have route : g.Route (k j) π (a (c.owner j)) (b (c.owner j))
      (loc e (c.owner j)) (z (c.owner j)) (if choice e (c.owner j) then B j else A j) := by
    unfold loc
    cases h : choice e (c.owner j) with
    | false => exact leftB j seg
    | true => exact rightB j seg
  exact route _ _ _ _ _ _
    (fun _ _ h => congrArg (c.code j) (h.1.1 (c.owner j) rfl))
    (fun _ _ h => congrArg (c.code j) (h.2 (c.owner j) rfl))
    (fun _ _ h => h.1.2 j (left c g a b j) rfl)
    (fun _ _ h => h.1.2 j (right c g a b j) rfl)

end Chunks
end AtgCheck.Motion
