import AtgCheck.PlatformSynthesis

/-! Under the Section 15 price hypotheses the obstruction is on a
particular fitting graph returned by descent. It holds even if one
only tries to install that graph, and for any larger pass budget. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {b : Budget} {D : ℕ → ℕ} {n j k W l L H m z : ℕ} {r : Series.Rate} {c : Config r}
  [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l} {C : ClockFor K}
  {g : Geometry} {a : Platform F b D n}

theorem Sources.mono {i : ℕ} (src : a.Sources c g j C L H m) (le : i ≤ j) :
    a.Sources c g i C L H m :=
  fun h t x sz bits high => src h t x sz (bits.trans (Nat.mul_le_mul_right _ le)) high

omit [NeZero k] [NeZero l] in
theorem Fits.mono {i : ℕ} {x} (fit : a.Fits c i z x) (le : i ≤ j) :
    a.Fits c j z x :=
  ⟨fit.size,fit.switches.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)),fit.broadcast⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem blocked (align : c.A = b.A) (margin : r.ε < c.A) (g : Geometry) (z : ℕ)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n)
    (flat : AdmitsRationalPrice F)
    (width : 512*Poles.ceiling F < g.delta/2*2^b.r)
    (small : Slow StageDescent.Series.J (fun n => D n)) :
    ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∀ (a : Platform F b D n) (i : ℕ), j ≤ i →
      a.Sources c g i C L H m →
      ∃ y, a.Fits c i z (some y) ∧
        (∀ p, Saved (Frame.cost a.frame.layout) (b.E n) (e b.A n*StageDescent.Series.H u n)
          (g.delta/2) (network a.board.devices p) ((a.archive.graph y).a.value p)) ∧
        ¬Nonempty (Installation (D:=D) b n (a.archive.graph y)) ∧
        ¬Nonempty (Dispatch.Second (D:=D) b n (a.archive.graph y)) ∧
        ¬a.Targets c i z := by
  obtain ⟨j,u,le,h⟩ := uniform c g (Poles.ceiling F) b.K z
  refine ⟨j,u,le,?_⟩
  filter_upwards [h,routing,Dispatch.eventual b,b.admits,e_eq c.A,eventually_gt_atTop 0,
    b.impossible flat u (half_pos g.positive) width (allowance_small b small)]
    with n th route window adm eq pos no a i more src
  have rails : Rails c.A n (b.E n) := align.symm ▸ window.alignment.valid
  obtain ⟨y,sz,bits,rep,saved⟩ := th.accelerate _ rails a.archive.program a.frame.layout _
    (Poles.width a.axes) (Frame.laws (Bundle.On.supp a.frame.on_sites))
    (layers (a.supply (src.mono more)) route th.ready rails) none le_rfl rfl
  have fit : a.Fits c j z y := ⟨sz,bits,rep⟩
  cases y with
  | none => exact (a.smaller margin pos eq fit).elim
  | some y =>
    have saving : ∀ p, Saved (Frame.cost a.frame.layout) (b.E n)
        (e b.A n*StageDescent.Series.H u n) (g.delta/2)
        (network a.board.devices p) ((a.archive.graph y).a.value p) := by
      intro p
      rw [←align,←a.archive.begin]
      exact saved p
    have fail : ¬Nonempty (Installation (D:=D) b n (a.archive.graph y)) := by
      rintro ⟨w⟩
      exact no.false (w.premises adm window.branch a.axes a.count saving)
    have second : ¬Nonempty (Dispatch.Second (D:=D) b n (a.archive.graph y)) :=
      fun t => fail ⟨t.some.install window⟩
    exact ⟨y,fit.mono more,saving,fail,second,fun target => second (target y (fit.mono more))⟩

/-- Failure is either on an eligible input or on a fitted successor
whose scalar second pass already exists. -/
def Failure (a : Platform F b D n) (c : Config r) (g : Geometry) (j z : ℕ)
    (C : ClockFor K) (L H m : ℕ) :=
  (∃ (ready : c.Valid n) (rails : Rails c.A n (b.E n)), ∃ x,
    (a.archive.program.size x:ℝ) ≤ Rate.startCap c.A n ∧
    a.archive.program.bits x ≤ j*(c.L*(n+1)^2) ∧
    (e c.A n:ℝ) ≤ a.archive.program.size x ∧
    IsEmpty (Machine a c g ready rails x C L H m)) ∨
  (∃ y, a.Fits c j z (some y) ∧
    (∃ p, Bounded b n p ∧ (a.archive.graph y).Reduced p (b.z n)) ∧
    ¬Nonempty (Installation (D:=D) b n (a.archive.graph y)) ∧
    ¬Nonempty (Dispatch.Second (D:=D) b n (a.archive.graph y)))

omit [NeZero l] in
theorem boundary_from_gap {bits : ℕ} (gap : AtgCheck.Mesh.Gap (k+1) bits)
    (flat : AdmitsRationalPrice F) (g : Geometry)
    (width : 512*Poles.ceiling F < g.delta/2*2^b.r)
    (small : Slow StageDescent.Series.J (fun n => D n))
    (r : Series.Rate) (p₀ : ℚ) (hp : 1 < p₀) (minW : ℕ) :
    ∃ W : ℕ, minW ≤ W ∧ 13 ≤ r.κ*W ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P k W (length k W)) (C : ClockFor K), ∀ L H,
          ∃ m, (∀ᶠ n in atTop, Covers C r.κ L H m n) ∧
          ∀ (c : Config r), c.A = b.A → c.w = W → r.ε < c.A → ∀ z,
          ∃ j : ℕ, (c.A:ℝ) < j*r.drop ∧
            ∀ᶠ n in atTop, ∀ (a : Platform F b D n) (i : ℕ), j ≤ i →
              a.Failure c g i z C L H m := by
  obtain ⟨W,mn,growth,_,all⟩ := scales gap p₀ hp r.pos minW
  refine ⟨W,mn,growth,?_⟩
  filter_upwards [all] with M hw
  obtain ⟨P,e,t,f,h,K,C,works⟩ := hw
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,route⟩ := works L H
  refine ⟨m,route,fun c align _ margin z => ?_⟩
  obtain ⟨j,_,le,no⟩ := blocked align margin g z route flat width small
  refine ⟨j,le,?_⟩
  filter_upwards [no,Dispatch.universal b] with n bad scalar a i hi
  by_cases src : a.Sources c g i C L H m
  · obtain ⟨y,fit,_,ins,second,_⟩ := bad a i hi src
    obtain ⟨p,cap,_,pass⟩ := scalar (a.archive.graph y)
    exact Or.inr ⟨y,fit,⟨p,cap,pass⟩,ins,second⟩
  · unfold Sources at src
    push Not at src
    exact Or.inl src

end AtgCheck.Feedback.Bridge.Platform
