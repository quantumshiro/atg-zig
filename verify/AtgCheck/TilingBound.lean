import AtgCheck.TileFlux
import AtgCheck.MeshLower
import AtgCheck.CheckNoise

/-! One boundary estimate, uniform over all tilings in a ball. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem test_tiling (K : Type) [RCLike K] (flat : AdmitsRationalPrice E)
    {m : Mode} (hm : Valid m) (B L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (Q n₀ : ℕ), ∀ n ≥ n₀, ∀ (b : Bundle E)
      (T C D : Type) [Fintype T] [Fintype C] [Fintype D] (a : Tiling b T C D)
      (o : T → E) (z : C → E), a.fits o z →
      ∀ ρ : ℝ, 0 < ρ → (∀ i, ‖ρ • z i‖ ≤ B) →
      ∀ (r h : ℕ) (v c : ℝ) (x : Tiles b T r → K),
        (∑ i, bits (Alpha b D r i)) ≤ L*n →
        (↑(Q*n) : ℝ) + L*n ≤ v → precisionCost m h ≤ δ*n →
        Tight m v h (stackY K b T r) x → 0 ≤ c →
        (∀ p : Price K E, Short p → Fits p (tensorObj (stack b o r) x) c) →
        ρ * (Fintype.card T * r : ℕ) * b.charge W ≤ ρ*c + ε*n := by
  obtain ⟨μ,ang⟩ := Flux.angular.exists_measure E
  obtain ⟨δ,hδ,Q,n₀,step⟩ := bounded_boundary K flat ang hm B L he
  refine ⟨δ,hδ,Q,n₀,?_⟩
  intro n hn b T C D _ _ _ a o z fit ρ hr rad r h v c x load small paid tight hc hp
  have budget : (↑(Q*n) : ℝ) + bits (Outside b D r) ≤ v := by
    rw [Outside,bits_pi]
    exact (add_le_add le_rfl load).trans small
  obtain ⟨s,u,near⟩ := a.contract hm (q := Q*n) budget tight (stack b o r)
  have bound (p : Price K E) (hs : Short p) :
      Fits p (tensorObj (a.outside z r) (bucket a.syndrome s u x)) c :=
    (hp p hs).res (a.bucket_price o z fit s u x)
  obtain ⟨pick,int,eq⟩ := a.integrate o z fit ang ρ r
  have result := step n hn (Leg b D r) (Alpha b D r) load (a.placement z) ρ hr
    (fun i => rad _) (a.boundary s u) (bucket a.syndrome s u x) (a.nonzero s u) (a.signed s u)
    (fun g => incoming b D r (pick g)) (fun g => a.decode s u (pick g))
    h paid near c hc bound int
  exact eq.symm.trans_le result

end AtgCheck.Volume
