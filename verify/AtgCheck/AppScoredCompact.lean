import AtgCheck.AppScoredApprox

/-! Extend finite placements from below. The supremum of actual
finite spectral values is an integral of the maximum over bases. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype I] [Fintype R] {v : Columns K I R}
  {P Q : I → Set (Pos E)} {U : I → Finset (Pos E)} {ε : ℝ}

variable [LinearOrder R] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} (p : Price K E) (hp : p.d = dist) (law : Logistic ν) (hv : spans v)


def samples (p : Price K E) (v : Columns K I R) (P : I → Set (Pos E)) : Set ℝ :=
  {c | ∃ U : I → Finset (Pos E), (∀ i, (U i).Nonempty) ∧ (∀ i, ↑(U i) ⊆ P i) ∧
    cost p (lines v U) = c}

def bodyValue (p : Price K E) (v : Columns K I R) (P : I → Set (Pos E)) := sSup (samples p v P)

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
lemma samples_ne (v : Columns K I R) (h : ∀ i, (P i).Nonempty) :
    (samples p v P).Nonempty := by
  choose b hb using h
  exact ⟨_,fun i => {b i},fun i => single _,fun i => by simpa using hb i,rfl⟩

include hp law hv

lemma polytope_mean (h : ∀ i, (U i).Nonempty) :
    cost p (lines v U) = bodyMean ν hv (fun i => (U i : Set (Pos E))) := by
  rw [bodyMean,bodyMax_fin hv h,polytope_cost p hp law hv h]

lemma samples_lub (h : ∀ i, Body (P i)) :
    IsLUB (samples p v P) (bodyMean ν hv P) := by
  constructor
  · rintro _ ⟨U,u,sub,rfl⟩
    rw [polytope_mean p hp law hv u]
    have g := fun i => finite_body (u i)
    exact integral_mono (bodyMax_int hv law g) (bodyMax_int hv law h) (bodyMax_mono hv g h sub)
  intro c hc
  have l : Tendsto (fun e : ℝ => c + e * sensitivity R ν) (𝓝[>] 0) (𝓝 c) := by
    have t : Continuous (fun e : ℝ => c + e * sensitivity R ν) := by fun_prop
    simpa using (t.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with e he
  choose U u sub cov using fun i => (h i).sample (show 0 < e from he)
  have g := fun i => finite_body (u i)
  have a := bodyMean_dist hv law h g (ε := e) cov
  rw [← polytope_mean p hp law hv u] at a
  exact a.trans (add_le_add_left (hc (show cost p (lines v U) ∈ samples p v P from
    ⟨U,u,sub,rfl⟩)) _)

theorem compact_formula (h : ∀ i, Body (P i)) :
    bodyValue p v P = bodyMean ν hv P :=
  ((samples_lub p hp law hv h).csSup_eq (samples_ne p v (fun i => (h i).ne)))

theorem compact_extends (u : ∀ i, (U i).Nonempty) :
    bodyValue p v (fun i => (U i : Set (Pos E))) = cost p (lines v U) := by
  rw [compact_formula p hp law hv (fun i => finite_body (u i)),polytope_mean p hp law hv u]

theorem compact_lipschitz (h : ∀ i, Body (P i)) (g : ∀ i, Body (Q i))
    (d : ∀ i, Metric.hausdorffDist (P i) (Q i) ≤ ε) :
    |bodyValue p v P - bodyValue p v Q| ≤ ε * sensitivity R ν := by
  rw [compact_formula p hp law hv h,compact_formula p hp law hv g]
  exact bodyMean_lipschitz hv law h g d

end AtgCheck.Scored
