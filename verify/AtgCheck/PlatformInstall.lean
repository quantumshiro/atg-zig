import AtgCheck.PlatformAllocation

/-! Compile a second pass and all of its kept settings into one
installation. The label and path estimates are uniform in the choice
of exterior, graph, assignment and source. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {y : Display u.Input frame.Index (V n) (D n)}
  {p : Catalog y.Port frame.Index}

namespace Dispatch
namespace Layout
variable (a : Layout u p) (h₀ : Window b n) (v : a.Choices)

/-- Local checks for a single setting and source. Only the statements
about individual tasks and fields may depend on the source. The
instruction list in schedule was fixed by the allocation. -/
structure Tests (q : Word ((h n)^2)) (k : p.Kept (b.E n)) where
  wires : Link ((((a.processor h₀ v).boot (a.script h₀ v)).draw q).book.run q)
    y.a (p.jobs k.val) ((a.script h₀ v).work k).length (T n)
  Rule : Type
  [rules : Fintype Rule]
  fields : wires.Fields (p.old k.val) (((a.script h₀ v).work k).visible q) Rule
  gates : (p.jobs k.val).Job → List (Link.Op u.pins)
  schedule : a.plan v (some k) = fields.schedule (Link.Distribute.worker wires.owner gates)
  gate : ∀ x z r, wires.Good (p.old k.val) x z r → ∀ i,
    Product.scores (((a.script h₀ v).work k).visible q (wires.owner i) x z) (gates i) =
      (p.jobs k.val).eval i ((((a.processor h₀ v).boot (a.script h₀ v)).main q).pins r) x
        ((p.jobs k.val).layout wires.layout (wires.wire.data z))

attribute [instance] Tests.rules

def routed (t : ∀ q k, a.Tests h₀ v q k) :
    (a.processor h₀ v).Routed (a.script h₀ v) where
  owner := a.rails.owner
  compare i q x z := a.rails.compare i _ x (a.read i x q _)
  link q k := (t q k).wires
  guards q k := by
    let s := t q k
    letI : Fintype s.Rule := s.rules
    change s.wires.Guards (((a.processor h₀ v).boot (a.script h₀ v)).main q) (p.old k.val)
      (((a.script h₀ v).work k).visible q) (a.plan v (some k))
    rw [s.schedule]
    exact s.fields.compile s.gates s.gate

end Layout

structure Second (b : Budget) (n : ℕ)
    {u : Board frame (b.controller n) ((h n)^2) (T n)}
    (y : Display u.Input frame.Index (V n) (D n)) where
  catalog : Catalog y.Port frame.Index
  traffic : ∀ i, ((catalog.jobs i).graph.bits:ℝ) ≤ b.X n + (b.S n:ℝ)*hp (-0.01) n
  pass : Passes y.graph catalog (V n) (b.m n+1+y.a.bits) (b.z n)
  placement : Layout u catalog
  tests : ∀ (h₀ : Window b n) (v : placement.Choices) q k,
    Nonempty (placement.Tests h₀ v q k)

def Second.install (a : Second (D:=D) b n y) (h₀ : Window b n) :
    Installation (D:=D) b n y where
  catalog := a.catalog
  capacity := ⟨a.placement.header,a.traffic⟩
  reduced := Display.reduce a.pass
  script := a.placement.script h₀ (a.placement.allocate h₀)
  engine := .routed _ (a.placement.routed h₀ (a.placement.allocate h₀)
    (fun q k => (a.tests h₀ _ q k).some))

end Dispatch

namespace Platform
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : Series.Rate}
  {c : Config r} {j z : ℕ}

def SecondPass (a : Platform F b D n) (c : Config r) (j z : ℕ) :=
  ∀ i, a.Fits c j z i → Nonempty (Dispatch.Second (D:=D) b n (a.archive.display i))

theorem install (a : Platform F b D n) (h : Dispatch.Window b n)
    (pass : a.SecondPass c j z) : a.Install c j z := by
  intro i f
  obtain ⟨v⟩ := pass i f
  exact ⟨v.install h⟩

theorem install_eventually (b : Budget) :
    ∀ᶠ n in atTop, ∀ (a : Platform F b D n) (c : Config r) (j z : ℕ),
      a.SecondPass c j z → a.Install c j z :=
  (Dispatch.eventual b).mono fun _ h a _ _ _ => a.install h

end Platform
end AtgCheck.Feedback.Bridge
