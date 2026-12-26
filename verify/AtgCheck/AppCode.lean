import AtgCheck.AppDelivery

/-! Appendix A. The two digit transports give matching lower and upper
bounds as the pole dilation grows. This proves the greedy formula and
the Gaussian rank integral, also for affine cosets over arbitrary fields. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)
open Pole Filter MeasureTheory ProbabilityTheory

variable [Fintype C]

include hp in
lemma gather_digits [Infinite K] {t : ℝ} (ht : 0 ≤ t) :
    W (tips (normals x)) * bits C ≤ p ((symbols f sep x).obj K) + into f x t := by
  have h := mail f x p hp ((symbols f sep x).copies (spoke x t))
    (Ket.label C (spoke x (t+1))) t x (fun _ _ => {0}) (by
      intro v i z c d e
      exact congrArg (position _) ((repeated_iff ..).mp e z i rfl)) (by
      intro s c d recd
      rw [Ket.sees_label]
      intro v e
      exact (digits f _ (reading_inj x v) sep).injective
        (funext fun i => recd v i 0 (mem_singleton_self _) (by simp [e])))
  rw [spokes_price _ _ _ _ hp ht,spokes_label _ _ hp (by positivity)] at h
  unfold into
  linarith only [h]

include hp in
lemma send_digits [Infinite K] {t : ℝ} (ht : 0 ≤ t) :
    p ((symbols f sep x).obj K) + W (tips (normals x)) * bits C ≤ outOf f x t := by
  have h := mail f x p hp (Ket.label C (spoke x t))
    ((symbols f sep x).copies (spoke x (t+1))) t (fun _ => 0) (later x) (by
      intro v i z c d e
      rw [Ket.sees_label] at e
      rw [e z (zero_add _)]) (by
      intro s c d recd
      rw [repeated_iff]
      intro v i e
      apply recover_symbol f (reading x v)
      intro j h
      exact recd v j (x i) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        (e.trans (add_comm ..)))
  rw [spokes_label _ _ hp ht,spokes_price _ _ _ _ hp (by positivity)] at h
  unfold outOf
  linarith only [h]

variable [Nonempty I]

include hp in
lemma formula [Infinite K] :
    p ((symbols f sep x).obj K) = expectation f x := by
  have lo : W (tips (normals x)) * bits C ≤
      p ((symbols f sep x).obj K) + (bits C * W (tips (normals x)) - expectation f x) :=
    ge_of_tendsto (tendsto_const_nhds.add (into_limit f x sep))
      ((eventually_ge_atTop 0).mono (fun _ h => gather_digits f sep x p hp h))
  have hi : p ((symbols f sep x).obj K) + W (tips (normals x)) * bits C ≤
      bits C * W (tips (normals x)) + expectation f x :=
    ge_of_tendsto (out_limit f x sep)
      ((eventually_ge_atTop 0).mono (fun _ h => send_digits f sep x p hp h))
  linarith only [lo,hi]

include hp in
theorem projection_order :
    p ((symbols f sep x).obj K) = expectation f x := by
  let σ := algebraMap K (AlgebraicClosure K)
  obtain ⟨q,e⟩ := extend_field σ p
  have hd := (extended_d σ p q e).trans hp
  rw [← e,Ket.extended]
  exact formula _ _ _ _ hd

variable (z : ∀ i, A i)

def coset (sep : Separates f) (x : I → E) : Ket E C where
  X := ∀ i, A i
  lay := (symbols f sep x).lay
  word c i := z i + f i c
  inj := fun _ _ h => sep (funext fun i => add_left_cancel (congrFun h i))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [Nonempty I] in
lemma coset_price :
    p ((coset f z sep x).obj K) = p ((symbols f sep x).obj K) := by
  apply Ket.price_eq
  intro s u w
  change (∀ i, s = x i → z i + f i u = z i + f i w) ↔ _
  simp [sees_symbols]

def flattening (K : Type) [Field K] (S : Finset I) :=
  table (proj f S) (proj f Sᶜ) (sectionAt z S) (sectionAt z Sᶜ) K

def rankLevel (K : Type) [Field K] (g : E) (t : ℝ) :=
  Real.logb 2 (flattening f z K (above (heights x g) t)).rank

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty I] in
lemma rank_level (K : Type) [Field K] (g : E) : rankLevel f x z K g = level f (heights x g) := by
  funext t
  rw [rankLevel,flattening,state_rank]
  rfl

include hp in
theorem gaussian_cut :
    p ((coset f z sep x).obj K) =
      Real.sqrt (2 * Real.pi) / 2 * ∫ g, (∫ t, rankLevel f x z K g t) ∂stdGaussian E := by
  rw [coset_price,projection_order f sep x p hp,← (gaussian_identity f x sep).2]
  simp_rw [rank_level]
  rfl

include hp in
theorem cut_formula :
    p ((symbols f sep x).obj K) = cutValue f x :=
  (projection_order f sep x p hp).trans (gaussian_identity f x sep).2.symm

end AtgCheck.Abelian
