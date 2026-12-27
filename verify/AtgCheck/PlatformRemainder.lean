import AtgCheck.PlatformCorrection

/-! Joint compilation forces a detectable correction in Theorem 9.1.
The input and coordinate are chosen before the decomposition. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware

theorem detectable {E : ℕ} (pos : 0 < E) {u v C G L : ℝ}
    (diff : ¬Close (920*E) (920*E) u v)
    (eq : u-v = C+G+L) (grid : Grid 2 (1000*E:ℤ) G)
    (err : ‖L‖ ≤ ((2:ℝ)^(1000*E))⁻¹) :
    ¬Close (1000*E) (1000*E) C 0 := by
  intro near
  have cg : Close (1000*E) (1000*E) u (C+v) := by
    refine ⟨G,by simpa using grid,?_⟩
    rwa [show u-(C+v)-G = L by linarith]
  have cv : Close (1000*E) (1000*E) (C+v) v := by simpa [Close] using near
  exact diff ((cg.weaken (p':=920*E) (q':=920*E+1) (by omega) (by omega)).triangle
    (cv.weaken (by omega) (by omega)))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {b : Budget} {D : ℕ → ℕ} {n j k W l L H m z : ℕ} {r : Series.Rate} {c : Config r}
  [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l} {C : ClockFor K}

theorem remainder (align : c.A = b.A) (margin : r.ε < c.A) (g : Geometry) (z : ℕ)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n)
    (slow : Slow J (fun n => D n)) :
    ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∀ (a : Platform F b D n),
      a.Sources c g j C L H m → a.Targets c j z →
      ∃ i, a.Fits c j z (some i) ∧
        (∀ p, Saved (Frame.cost a.frame.layout) (b.E n) (e b.A n*StageDescent.Series.H u n)
          (g.delta/2) (network a.board.devices p) ((a.archive.graph i).a.value p)) ∧
        ∃ p x, ∀ d G L : ℝ,
          network a.board.devices p x - (a.archive.graph i).a.value p x = d+G+L →
          Grid 2 (1000*b.E n:ℤ) G → ‖L‖ ≤ ((2:ℝ)^(1000*b.E n))⁻¹ →
          ¬Close (1000*b.E n) (1000*b.E n) d 0 := by
  obtain ⟨j,u,h,all⟩ := compile (F:=F) c b g margin align z routing
  refine ⟨j,u,h,?_⟩
  filter_upwards [all,Installation.requires_correction b slow,e_eq c.A,eventually_gt_atTop 0]
    with n success no eq pos a src tgt
  obtain ⟨_,_,_,⟨i,fit,w,saved,_⟩,_⟩ := success a src tgt
  cases i with
  | none => exact (a.smaller margin pos eq fit).elim
  | some i =>
    have h : ¬∀ p x, Close (920*b.E n) (920*b.E n) (network a.board.devices p x)
        ((a.archive.graph i).a.value p x) :=
      fun near => (no (u:=a.board) (a.archive.graph i) near).false w
    push Not at h
    obtain ⟨p,x,diff⟩ := h
    exact ⟨i,fit,saved,p,x,fun _ _ _ => detectable (b.Epos n) diff⟩

end AtgCheck.Feedback.Bridge.Platform
