import AtgCheck.FluxFan

/-! Marginal cost of adding an outer pole to the translated inner fan. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Fan
variable [Fintype U] [Nonempty U] {B η : ℝ} (a : Fan U E B η)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [BorelSpace E] [Nonempty U] in
lemma separated (ang : Angular E μ) :
    ∀ᵐ g ∂μ, ∀ u v, ⟪g,a.pole u⟫ = ⟪g,a.pole v⟫ → u = v := by
  apply ae_all_iff.mpr
  intro u
  apply ae_all_iff.mpr
  intro v
  by_cases e : u = v
  · exact .of_forall fun _ _ => e
  have ne : a.pole u - a.pole v ≠ 0 :=
    sub_ne_zero.mpr (fun h => e (a.injective ((smul_right_inj a.positive.ne').mp h)))
  filter_upwards [ang.regular _ ne] with g hg
  rw [real_inner_comm,inner_sub_right] at hg
  exact fun eq => False.elim (hg (sub_eq_zero.mpr eq))

def fee (μ : Measure E) (x : S → E) (j : U × S) : ℝ :=
  Pole.fee μ 1 a.ne (Finset.singleton_nonempty (0:E)) (x j.2) (a.pole j.1)

variable [Fintype S]
theorem integral (ang : Angular E μ) (x : S → E) (hx : ∀ s, ‖x s‖ ≤ B)
    (w : U × S → ℝ) (z : ℝ) (total : ∀ u, ∑ s, w (u,s) = z) :
    let f := fun g => ∑ s, w (a.pick g,s) * ⟪x s,g⟫
    Integrable f μ ∧
      ∫ g, f g ∂μ = z * W a.poles - ∑ j, w j * a.fee μ x j := by
  intro f
  have zero : ({(0:E)} : Finset E).Nonempty := Finset.singleton_nonempty _
  have id (g : E) : support _ zero g = 0 := by simp [support]
  have eq := (Pole.angular ang).flux a.ne a.pole x (fun _ _ => {(0:E)})
    (fun _ _ => zero) (fun u s => w (u,s)) z f (by
      filter_upwards [a.separated ang,ang.unit] with g unique unit
      refine ⟨a.pick g,fun v => ?_,total _,fun s => ?_,?_⟩
      · rw [a.peak]
        exact ⟨fun h => (unique _ _ h).symm,fun h => h ▸ rfl⟩
      · rw [id,sub_zero]
        exact a.dominates unit (hx s)
      simp only [id,sub_zero,f,real_inner_comm g])
  rw [Fintype.sum_prod_type]
  refine ⟨eq.1,?_⟩
  unfold fee
  rw [eq.2,one_mul]
  ring

omit [Fintype S] in
lemma marginal (ang : Angular E μ) (x : S → E) (j : U × S) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ H in atTop, ∀ hH : 0 ≤ H,
      (Plot.mk x a.pole H hH).gain j ≤ a.fee μ x j + τ := by
  have lim := (Pole.angular ang).limit (a.mem j.1)
    (Finset.singleton_nonempty (0:E)) (x j.2)
  have later := lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hτ))
  filter_upwards [later] with H hH
  intro hn
  simpa [Plot.gain,Plot.cloud,Plot.V,Plot.outer,poles,fee,Pole.fee] using hH.le

end Fan
end AtgCheck.Flux
