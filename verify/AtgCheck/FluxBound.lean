import AtgCheck.FluxLimit

/-! Lemma 7.1 in the full upstream format. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [RCLike K]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
lemma read_shared (b : Bundle E) (k : ∀ j, b.P j) :
    Function.Bijective (fun x : Function.support (b.Y K) => fun j => x.val j (k j)) := by
  have eq (x : Function.support (b.Y K)) : b.Agree x.val := by
    by_contra bad
    exact x.prop (by rw [b.Y_apply,if_neg bad])
  constructor
  · intro x y e
    exact Subtype.ext (funext fun j => funext fun i =>
      (eq x j i (k j)).trans ((congrFun e j).trans (eq y j (k j) i)))
  intro z
  let w : b.Index := fun j _ => z j
  have ok : b.Agree w := fun _ _ _ => rfl
  exact ⟨⟨w,show b.Y K w ≠ 0 by rw [b.Y_apply,if_pos ok]; exact one_ne_zero⟩,rfl⟩

lemma demo (ang : Angular E μ) (b : Bundle E) (k : E → ∀ j, b.P j)
    (optimal : ∀ g, ‖g‖ = 1 → ∀ j i, ⟪b.loc j i,g⟫ ≤ ⟪b.loc j (k g j),g⟫) :
    let f := fun g => ∑ j, bits (b.A j) * ⟪b.loc j (k g j), g⟫
    Integrable f μ ∧ (∫ g, f g ∂μ) = b.charge W := by
  intro f
  let F (j : b.J) (g : E) := bits (b.A j) * support (b.ends j) (b.ends_nonempty j) g
  have eq : f =ᵐ[μ] fun g => ∑ j, F j g := by
    filter_upwards [ang.unit] with g hg
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    rw [real_inner_comm]
    congr 1
    apply le_antisymm (Finset.le_sup' (fun x => ⟪g,x⟫) (b.mem_ends j _))
    apply Finset.sup'_le
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simpa only [real_inner_comm g] using optimal g hg j i
  have int (j) (_ : j ∈ Finset.univ) : Integrable (F j) μ :=
    ((Pole.angular ang).int_support _ (b.ends_nonempty j)).const_mul _
  refine ⟨(integrable_finsetSum _ int).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_finsetSum _ int]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  rw [integral_const_mul,(Pole.angular ang).eqn _ (b.ends_nonempty j),one_mul,mul_comm]

theorem boundary (K : Type) [RCLike K] [Nontrivial E] (ang : Angular E μ) :
    Boundary K E μ where
  pivot b := by
    choose k _ best using fun (g : E) (j : b.J) =>
      Finset.exists_max_image Finset.univ (fun i => ⟪b.loc j i,g⟫) Finset.univ_nonempty
    exact ⟨k,fun g j i => best g j i (Finset.mem_univ i)⟩
  demo b k opt := ⟨fun g => read_shared b (k g),demo ang b k opt⟩
  bound _ s m hm R ε hε := by
    let B := ∑ x ∈ s, ‖x‖
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hx (x : s) : ‖x.val‖ ≤ B :=
      Finset.single_le_sum (f := fun v => ‖v‖) (fun _ _ => norm_nonneg _) x.prop
    let e := ε / 3
    have he : 0 < e := by unfold e; positivity
    obtain ⟨η,hη,small,prec⟩ := tune (μ.real Set.univ * 2 * R * B) he
    obtain ⟨U,_,_,⟨a⟩⟩ := net (E := E) hB hη small
    obtain ⟨δ,hδ,Q,n₀,step⟩ := a.bound ang _ hx K hm R he prec
    refine ⟨δ,hδ,Q,n₀,?_⟩
    intro n hn I _ D _ _ load x place b b' live sign walls inc nw loc dec h fee near c pos cost
    let o : I → s := fun i => ⟨x i,place i⟩
    have : Nonempty (Codes b) := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp live
      exact ⟨⟨i,hi⟩⟩
    have eq : Finset.univ.image ((↑) : s → E) = s := by
      rw [Finset.univ_eq_attach,Finset.attach_image_val]
    have res := step n hn I D load o b b' sign walls inc nw loc dec h fee near c pos
      (by rw [eq]; exact cost)
    rw [show 3*e = ε by unfold e; ring] at res
    exact res

theorem flux : Copy.Flux where
  boundary K _F _ _ _ _ _ _ _ _ ang := boundary K ang

theorem angular : Copy.AngularLaw := Pole.assemblyStepAngular

end AtgCheck.Flux
