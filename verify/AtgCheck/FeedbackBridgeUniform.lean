import AtgCheck.FeedbackBridgeFinish

/-! Uniform size, precision and self-application at the same scale.
The local installation service is only queried for the chosen graph,
after paying for the switches and checking replica divisibility. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {b : Budget} {r : Series.Rate} {c : Config r} {g : Geometry}
  {n j z u : ℕ} {D : ℕ → ℕ}

structure Platform (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : Budget) (D : ℕ → ℕ) (n : ℕ) where
  frame : Bundle F
  axes : Opposite F frame
  count : b.E n = Fintype.card frame.J
  board : Board frame (b.controller n) ((h n)^2) (T n)
  archive : board.Archive (V n) (D n)

namespace Platform
variable (a : Platform F b D n)

/-- Bounds requested by the side compressor. -/
structure Fits (c : Config r) (j z : ℕ) (i : Option a.archive.State) : Prop where
  size : ((a.archive.display i).size:ℝ)+switches c.A z n ≤ (e c.A n:ℝ)*hp r.ε n
  switches : (a.archive.display i).occupied ≤ j*c.L*(n+1)^2
  broadcast : ∃ q : ℕ, 2^(a.archive.display i).occupied * H b.K n * q = T n ∧ 0 < q

def Layers (c : Config r) (g : Geometry) (j : ℕ) :=
  ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)),
    c.Builds a.archive.program a.frame.layout g ready rails j

def Install (c : Config r) (j z : ℕ) :=
  ∀ i, a.Fits c j z i → Nonempty (Installation (D:=D) b n (a.archive.display i))

def Result (c : Config r) (g : Geometry) (j z u : ℕ) :=
  ∃ i, a.Fits c j z i ∧
    ∃ w : Installation (D:=D) b n (a.archive.display i),
      (∀ p, Saved (Frame.cost a.frame.layout) (b.E n) (e b.A n*H u n) (g.delta/2)
        (network a.board.devices p) ((a.archive.display i).a.value p)) ∧
      (w.cpu.controller w.code).Z (network a.board.devices) =
        a.frame.Y ℝ + (w.cpu.plan w.code).reduced

theorem assemble (eq : c.A = b.A) (aligned : b.Aligned n)
    (th : Threshold c g (Poles.ceiling F) b.K z j u n)
    (layers : a.Layers c g j) (install : a.Install c j z) :
    a.Result c g j z u := by
  have rails : Rails c.A n (b.E n) := eq.symm ▸ aligned.valid
  obtain ⟨i,sz,hb,t,saved⟩ := th.accelerate _ rails a.archive.program a.frame.layout _
    (Poles.width a.axes) (Frame.laws (Bundle.On.supp a.frame.on_sites))
    (layers th.ready rails) none le_rfl rfl
  have f : a.Fits c j z i := ⟨sz,hb,t⟩
  obtain ⟨w⟩ := install i f
  refine ⟨i,f,w,fun p => ?_,w.identity⟩
  rw [←eq,←a.archive.begin]
  exact saved p

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem closes (adm : b.Admits n) (room : b.D n+1 ≤ b.m n)
    (h : a.Result c g j z u) :
    Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨_,_,w,save,_⟩ := h
  exact ⟨w.premises adm room a.axes a.count save⟩

end Platform

theorem simultaneous (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (eq : c.A = b.A) (g : Geometry) (z : ℕ) :
    ∃ j u : ℕ, (b.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
      a.Layers c g j → a.Install c j z →
        a.Result c g j z u ∧ Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨j,u,le,h⟩ := uniform c g (Poles.ceiling F) b.K z
  refine ⟨j,u,by rwa [←eq],?_⟩
  filter_upwards [h,b.eventual,b.admits,b.branch] with n th align ok room D a build install
  have q := a.assemble eq align th build install
  exact ⟨q,a.closes ok room q⟩

end AtgCheck.Feedback.Bridge
