import AtgCheck.CheckPrice
import AtgCheck.OptimalFlux

/-! The flux through external ports equals the total tile charge
after integration. The other terms form a linear functional. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

variable [Fintype T] [Fintype C] [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (o : T → E) (z : C → E)

lemma displacement (h : a.fits o z) (j) (i : b.P j) (g : E) :
    ∑ d, ⟪z (a.plug j i (.inr d)),g⟫ =
      ⟪(∑ c, z c) - ∑ t, o t,g⟫ - Fintype.card T * ⟪b.loc j i,g⟫ := by
  have eq := Equiv.sum_comp (a.plug j i) (fun c => ⟪z c,g⟫)
  rw [Fintype.sum_sum_type] at eq
  simp only [h j i,inner_add_left,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at eq
  rw [inner_sub_left,sum_inner,sum_inner]
  linarith only [eq]

def moved (ρ : ℝ) (i : Leg b D r) := ρ • a.placement z i
def offset (ρ : ℝ) (r : ℕ) :=
  Flux.vector (Alpha b D r) (a.moved z ρ) Finset.univ -
    ∑ j, (r * bits (b.A j) * ρ) • ((∑ c, z c) - ∑ t, o t)

lemma missing (h : a.fits o z) (ρ : ℝ) (r : ℕ) (j) (i : b.P j) (g : E) :
    ∑ d, ∑ k, bits (Alpha b D r (⟨j,i⟩,d,k)) * ⟪a.moved z ρ (⟨j,i⟩,d,k),g⟫ =
      ⟪(r * bits (b.A j) * ρ) • ((∑ c, z c) - ∑ t, o t), g⟫ -
        ρ * (Fintype.card T * r : ℕ) * (bits (b.A j) * ⟪b.loc j i,g⟫) := by
  simp only [Alpha,moved,placement,real_inner_smul_left,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [a.displacement o z h]
  push_cast
  ring

theorem flux_eq (h : a.fits o z) (ρ : ℝ) (r : ℕ) (p : Pivot b) (g : E) :
    Flux.score (Alpha b D r) (a.moved z ρ) (incoming b D r p) g =
      ⟪a.offset o z ρ r,g⟫ + ρ * (Fintype.card T * r : ℕ) *
        ∑ j, bits (b.A j) * ⟪b.loc j (p j),g⟫ := by
  unfold Flux.score
  rw [sum_incoming,offset,inner_sub_left,sum_inner,real_inner_comm g (Flux.vector ..),
    Flux.inner_vector]
  simp_rw [a.missing o z h ρ r]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold Flux.score
  ring


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem integrate (h : a.fits o z) (ang : Angular E μ) (ρ : ℝ) (r : ℕ) :
    ∃ p : E → Pivot b,
      let F (g : E) := Flux.score (Alpha b D r) (a.moved z ρ) (incoming b D r (p g)) g
      Integrable F μ ∧ (∫ g, F g ∂μ) = ρ * (Fintype.card T * r : ℕ) * b.charge W := by
  choose p _ high using fun (g : E) (j : b.J) =>
    Finset.exists_max_image Finset.univ (fun i => ⟪b.loc j i,g⟫) Finset.univ_nonempty
  refine ⟨p,?_⟩
  intro F
  let v := a.offset o z ρ r
  have linear : Integrable (fun g => ⟪v,g⟫) μ :=
    (Pole.angular ang).int.const_inner v
  have zero : (∫ g, ⟪v,g⟫ ∂μ) = 0 := by
    simpa [W_singleton] using ang.width _ (Finset.singleton_nonempty v)
  obtain ⟨integrable,price⟩ := Flux.demo ang b p fun g _ j i => high g j i (Finset.mem_univ i)
  let G := fun g => ∑ j, bits (b.A j) * ⟪b.loc j (p g j),g⟫
  have eq : F = fun g => ⟪v,g⟫ + ρ * (Fintype.card T * r : ℕ) * G g :=
    funext fun g => a.flux_eq o z h _ _ _ g
  rw [eq]
  refine ⟨linear.add (integrable.const_mul _),?_⟩
  rw [integral_add linear (integrable.const_mul _),zero,zero_add,integral_const_mul]
  exact congrArg _ price

end Tiling
end AtgCheck.Volume
