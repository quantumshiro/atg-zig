import AtgCheck.Accuracy

/-! Opposite wires in the unit ball. The bound is independent of the
number of different directions used by the wires. -/
noncomputable section
namespace AtgCheck.Poles
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

open ProbabilityTheory TensorRate.DiagonalPrice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def ceiling (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  |Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E| + 1

lemma positive : 0 < ceiling E := by unfold ceiling; positivity

variable {b : Bundle E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_one (h : Opposite E b) (x : E) (hx : x ∈ b.sites) : ‖x‖ = 1 := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨y,hy,he⟩ := h.2 j
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl <;> simp [hy]

lemma width (h : Opposite E b) : W b.sites ≤ ceiling E := by
  rcases b.sites.eq_empty_or_nonempty with e|ne
  · rw [e,W_empty]; exact positive.le
  rw [W_eq ne,meanWidth]
  have bound : (∫ u, support b.sites ne u ∂stdGaussian E) ≤
      ∫ u : E, ‖u‖ ∂stdGaussian E := by
    apply integral_mono (integrable_support _ ne) (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm
    intro u
    apply Finset.sup'_le
    intro x hx
    simpa [norm_one h x hx] using real_inner_le_norm u x
  exact (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

lemma price (h : Opposite E b) :
    b.charge W = 2 * (Fintype.card b.J : ℝ) ∧ gather b 0 = 2 * (Fintype.card b.J : ℝ) := by
  have bit (j : b.J) : bits (b.A j) = 1 := by
    rw [bits,(h.1 j).1]
    norm_num [Real.logb_self_eq_one]
  have w (j : b.J) : W (b.ends j) = 2 := by
    obtain ⟨x,hx,he⟩ := h.2 j
    rw [he,W_pair,dist_comm,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hx]
    norm_num
  have card (j : b.J) : Fintype.card (b.P j) = 2 := by
    simpa [Nat.card_eq_fintype_card] using (h.1 j).2.1
  have norm (j : b.J) (i : b.P j) : dist (b.loc j i) 0 = 1 := by
    rw [dist_zero_right,norm_one h _ (b.on_sites j i)]
  simp [Bundle.charge,gather,w,bit,norm,card,mul_comm]

lemma least [Nontrivial E] (h : Opposite E b) :
    IsLeast (Set.range (fun o => gather b o - b.charge W)) 0 := by
  obtain ⟨w,g⟩ := price h
  refine ⟨⟨0,by simp [w,g]⟩,?_⟩
  rintro _ ⟨o,rfl⟩
  exact (le_max_left 0 _).trans (((Barrier.result (K := ℝ)).geometry _ b b.on_sites).1
    (0 : b.Index → ℝ) o)

end AtgCheck.Poles
