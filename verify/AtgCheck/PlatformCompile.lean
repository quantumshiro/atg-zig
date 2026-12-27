import AtgCheck.PlatformSupply
import AtgCheck.PlatformMenu

/-! Track the graph that actually changes. The full entry network
cannot fit the output target at a positive scale with ε < A. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {r : Series.Rate} {c : Config r} {b : Budget}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ℕ → ℕ} {n L H m j : ℕ} {g : Geometry}
namespace Platform

variable (a : Platform F b D n) {z u : ℕ}

omit [NeZero k] [NeZero l] in
theorem smaller (margin : r.ε < c.A) (pos : 0 < n)
    (eq : e c.A n * StageDescent.Series.H c.A n = T n * V n) :
    ¬a.Fits c j z none := by
  intro f
  have size : ((T n*V n:ℕ):ℝ) ≤ (e c.A n:ℝ)*hp r.ε n :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans f.size
  rw [←eq,Nat.cast_mul,← hp_nat] at size
  have lo : (1:ℝ) < h n := by rw [hreal];exact one_lt_pow₀ (by norm_num) pos.ne'
  rw [hp_real,hp_real] at size
  exact (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt lo margin)
    (Nat.cast_pos.mpr epos)).not_ge size

omit [NeZero k] [NeZero l] in
theorem capacity (install : a.Install c j z) {i} (fit : a.Fits c j z i) :
    12 ≤ a.board.commands ∧ 11 ≤ a.board.steps := by
  obtain ⟨w⟩ := install i fit
  cases w.engine with
  | @projected l _ r _ _ =>
    have g := r.code
    have t := r.time
    have : 0 < (3*l+3)*2^l := by positivity
    constructor <;> omega
  | product p _ _ | routed p _ =>
    have g := p.code
    have t := p.time
    constructor <;> omega

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem successor (margin : r.ε < c.A) (pos : 0 < n)
    (eq : e c.A n * StageDescent.Series.H c.A n = T n * V n)
    (align : c.A = b.A) (ok : b.Aligned n)
    (t : Threshold c g (Poles.ceiling F) b.K z j u n)
    (route : Covers C r.κ L H m n) (s : a.Supply c g j C L H m) :
    ∃ i, a.Fits c j z (some i) := by
  have rails : Rails c.A n (b.E n) := align.symm ▸ ok.valid
  obtain ⟨i,sz,bits,rep,_⟩ := t.accelerate _ rails a.archive.program a.frame.layout _
    (Poles.width a.axes) (Frame.laws (Bundle.On.supp a.frame.on_sites))
    (layers s route t.ready rails) none le_rfl rfl
  have fit : a.Fits c j z i := ⟨sz,bits,rep⟩
  cases i with
  | none => exact (a.smaller margin pos eq fit).elim
  | some i => exact ⟨i,fit⟩

def Sources (a : Platform F b D n) (c : Config r) (g : Geometry) (j : ℕ)
    (C : ClockFor K) (L H m : ℕ) :=
  ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)) x,
    (a.archive.program.size x:ℝ) ≤ Rate.startCap c.A n →
    a.archive.program.bits x ≤ j*(c.L*(n+1)^2) →
    (e c.A n:ℝ) ≤ a.archive.program.size x →
    Nonempty (Machine a c g ready rails x C L H m)

def Targets (a : Platform F b D n) (c : Config r) (j z : ℕ) :=
  ∀ i, a.Fits c j z (some i) → Nonempty (Dispatch.Second (D:=D) b n (a.archive.graph i))

theorem compile (c : Config r) (b : Budget) (g : Geometry)
    (margin : r.ε < c.A) (align : c.A = b.A) (z : ℕ)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n) :
    ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
      a.Sources c g j C L H m → a.Targets c j z →
        a.Supply c g j C L H m ∧ a.Install c j z ∧
        (∃ i, a.Fits c j z (some i)) ∧ a.Result c g j z u ∧
        Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨j,u,le,h⟩ := uniform c g (Poles.ceiling F) b.K z
  refine ⟨j,u,le,?_⟩
  filter_upwards [routing,Dispatch.eventual b,b.admits,h,e_eq c.A,eventually_gt_atTop 0]
    with n policy w adm th eq pos D a src target
  have s := a.supply src
  have ins : a.Install c j z := by
    apply a.install w
    rintro (_|i) f
    · exact (a.smaller margin pos eq f).elim
    · exact target i f
  have result := a.assemble align w.alignment th (layers s policy) ins
  exact ⟨s,ins,a.successor margin pos eq align w.alignment th policy s,result,
    a.closes adm w.branch result⟩

/- Fix the hardware first, then choose one threshold before seeing
the archive or any jobs. Both compilers use the same graph witness. -/
omit [NeZero l] in
theorem from_gap (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {gapBits : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) gapBits)
    (p₀ : ℚ) (hp : 1 < p₀) (r : Series.Rate) (minW : ℕ) :
    ∃ W : ℕ, minW ≤ W ∧ 13 ≤ r.κ*W ∧ (∃ a : ℕ, (W:ℝ)*(p₀:ℝ) = a) ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
          ∃ m, ∀ (b : Budget) (c : Config r), c.A = b.A → c.w = W → r.ε < c.A →
            ∀ (g : Geometry) (z : ℕ), ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
            ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
              a.Sources c g j C L H m → a.Targets c j z →
              a.Supply c g j C L H m ∧ a.Install c j z ∧
              (∃ i, a.Fits c j z (some i)) ∧ a.Result c g j z u ∧
              Nonempty (Premises F b u n (g.delta/2) (allowance b D n)) := by
  obtain ⟨W,mn,growth,div,all⟩ := scales gap p₀ hp r.pos minW
  refine ⟨W,mn,growth,div,?_⟩
  filter_upwards [all] with M hM
  obtain ⟨P,e,t,f,h,K,C,works⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,route⟩ := works L H
  exact ⟨m,fun b c eq _ margin g z => compile (F:=F) c b g margin eq z route⟩

end Platform
end AtgCheck.Feedback.Bridge
