import AtgCheck.StageDescentVolume

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! A finite run of the descent. The layer interface carries §13
replacements and rewirings. The spectral saving, high and low errors,
common denominator and combined term count are consequences. -/

variable {X : Type}

namespace Change

def chain {P : Price X} {r : ℝ} {p b n q : ℕ} {m : ℕ → ℕ}
    {v : ℕ → X → ℝ} {x : X → ℝ} (init : ∀ u, Close p p (x u) (v 0 u))
    (link : ∀ i, i < n → Change P r p p b (m i) (v i) (v (i+1)))
    (le : q+n ≤ p) : Change P r p q b (∑ i ∈ range n, m i) x (v n) := by
  induction n generalizing q with
  | zero =>
    rw [sum_range_zero]
    exact clean P r b (fun u => (init u).weaken le_rfl (by omega))
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (q:=q+1) (fun i hi => link i (by omega)) (by omega)).trans
      ((link n (by omega)).weaken le_rfl (by omega) le_rfl le_rfl)

end Change

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite X]

/-- A discarded product at the end of a §13 invocation. Its cells
are charged before the original rails are reconnected. -/
structure Wiring (L : Layout F X) (g : Geometry) (E U : ℕ) (x : X → ℝ) where
  s : Splice g E
  M : ℝ
  enough : g.η*s.q*E ≤ U/(2*M)
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  objects : I → Obj ℝ F
  center : I → F
  edges : J → F × F
  build : (Frame.cells objects center * Frame.wires edges).Res
    (Obj.map (fun a => (g.L₀*s.q) • a) (tensorObj L x))
  pay : ∀ p : I → Spatial ℝ F, (∀ i, objects i ≠ 0) →
    ∑ i, (p i).1 (objects i) ≤ 2*s.pairs - U/(2*M)
  distance : ∑ j, dist (edges j).1 (edges j).2 ≤ s.length

attribute [instance] Wiring.fi Wiring.fj

variable {L : Layout F X} {g : Geometry} {E U : ℕ} {x y : X → ℝ}

theorem Wiring.cost (w : Wiring L g E U x) : Frame.cost L x ((2-g.delta)*E) :=
  w.s.wired w.enough w.objects w.center w.edges w.build w.pay w.distance

/-- Parameters shared by all heights. A controls exponent increments
per unit volume and d bounds the old/new descriptor bit count. -/
structure Parameters where
  E : ℕ
  base : ℕ
  A : ℕ
  C : ℕ
  c : ℕ
  d : ℕ
  pos : 0 < E
  floor : E ≤ base
  precision : C + 5000 < c

namespace Parameters
variable (p : Parameters)

def window (i U : ℕ) (hu : volume p.base i ≤ U) : Window :=
  ⟨p.E,volume p.base i,U,p.C,p.c,p.pos,p.floor.trans (volume.lower ..),hu,p.precision⟩

def bits (n : ℕ) := 2048*p.E + (p.C+2+2*p.A)*volume p.base n

lemma bound {i n : ℕ} (hi : i ≤ n) (hu : volume p.base i ≤ U)
    (hU : U ≤ 2 * volume p.base i) :
    (p.window i U hu).budget (p.A*U) ≤ p.bits n := by
  unfold Window.budget Window.high window bits
  dsimp
  have h1 := Nat.mul_le_mul_left p.A hU
  have h2 := Nat.mul_le_mul_left (p.C+2+2*p.A) (volume.monotone p.base hi)
  nlinarith only [h1,h2]

end Parameters

structure Step (L : Layout F X) (g : Geometry) (p : Parameters) (i : ℕ) (x y : X → ℝ) where
  U : ℕ
  hu : volume p.base i ≤ U
  hU : U ≤ 2 * volume p.base i
  layer : Layer X (p.window i U hu)
  before : layer.input = x
  after : layer.next = y
  count : Fintype.card layer.Desc * Fintype.card layer.Setting ≤ 2^p.d
  shifts : ∀ d z, |layer.increment d z| ≤ (↑(p.A*U) : ℤ)
  wires : ∀ d z, layer.present d → layer.discard d z → Wiring L g p.E U (layer.group d z)

variable {p : Parameters} {i n : ℕ} {width : ℝ}

def Step.change (s : Step L g p i x y) (price : Laws (Frame.cost L) width) (hi : i ≤ n) :
    Change (Frame.cost L) ((2-g.delta)*p.E) (2048*p.E) (2048*p.E) (p.bits n) (2^p.d) x y := by
  simpa only [s.before,s.after] using (s.layer.change price s.shifts (fun d z h e => (s.wires d z h e).cost)).weaken
    (p' := 2048*p.E) (q' := 2048*p.E) le_rfl le_rfl (p.bound hi s.hu s.hU) s.count

/-- Start with the tagged permutation construction from §10.
The final exact evaluation of short calls preserves the end tensor. -/
structure Run (L : Layout F X) (g : Geometry) (p : Parameters) (n : ℕ) (x y : X → ℝ) where
  value : ℕ → X → ℝ
  initial : ∀ u, Close (2048*p.E) (2048*p.E) (x u) (value 0 u)
  step : ∀ i, i < n → Step L g p i (value i) (value (i+1))
  done : value n = y

/-- Error and price conclusions of Lemma 14.1. The small numerical
length side condition also covers the empty run. -/
def Run.descent (s : Run L g p n x y) (price : Laws (Frame.cost L) width)
    (hn : n ≤ 248*p.E) :
    Change (Frame.cost L) ((2-g.delta)*p.E) (1800*p.E) (1800*p.E)
      (p.bits n) (2^(p.d+n)) x y := by
  rw [← s.done]
  exact (Change.chain (m := fun _ => 2^p.d) (q := 1800*p.E) s.initial
      (fun i hi => (s.step i hi).change price hi.le) (by omega)).weaken
      (by omega) le_rfl le_rfl (volume.discarded (fun _ _ => le_rfl))

end AtgCheck.StageDescent
