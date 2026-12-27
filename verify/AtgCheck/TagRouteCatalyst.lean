import AtgCheck.TagRouteInvoice

/-! Exact size and location of the reserve for each parent. Its ratio to R is independent of precision, choice of tags, and word height. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Hardware
open Calibration Subdivision AtgCheck.Probe.Dyadic
variable [NeZero k] [NeZero l] {P : Params} {W g w L H : ℕ}
  {K : Kit P k W l}


open Traffic

abbrev Account (W g k : ℕ) := Column (2^g) (fixed W g).size × Fin k
def capacity (W k : ℕ) := 2*(1+Ribbon.cost (levels W))*k

lemma count_axes (W g k : ℕ) : Fintype.card (Account W g k) = capacity W k * 2^g := by
  have e := bus W g
  unfold Ribbon.bus at e
  rw [Fintype.card_prod,Fintype.card_fin,Express.columns,e,capacity]
  ring

def depot (C : ClockFor K) (p : Rule W g) (τ : Order g) (w : ℕ) :
    Depot (family C p τ w) (Account W g k) :=
  Station.depot (K.grid p τ) P C.localRules (C.spec.atHeight g w)
    (K.bounded p τ) ((count K p τ).le.trans (by rw [Settings.atHeight];simp [C.root]))
    C.fixed.extent C.fixed.label
    (C.fixed.threshold.le.trans (min_le_left ..)) (C.fixed.threshold.le.trans (min_le_right ..))

def rate (C : ClockFor K) :=
  capacity W k * C.spec.steps * (C.localRules.r * ⌈C.localRules.α⌉₊)

omit [NeZero k] in
lemma amount (C : ClockFor K) (g w : ℕ) :
    reserve (Account W g k) (C.spec.atHeight g w) C.localRules =
      rate C * (2^g*w) := by
  rw [reserve,Lines.reserve,count_axes,rate,bank]
  change _ * (C.spec.steps * (C.localRules.r * ⌈C.localRules.α⌉₊*w)) = _
  ring

variable {C : ClockFor K} {p : Rule W g} {τ : Order g}
  {R : C.localRules.Plan w L H}
  (h : (C.spec.atHeight g w).Good (K.layout p τ))
  (v : C.localRules.Valid (C.spec.atHeight g w))
  (o : (family C p τ w).Choices R)

omit [NeZero k] in
lemma tree (C : ClockFor K) :
    (C.localRules.r:ℝ)*C.localRules.b ≤ C.localRules.C := by
  rw [C.fixed.extent,C.fixed.label]
  exact C.fixed.tree

def statement : Statement :=
  (depot C p τ w).invoice h v (tree C) o

theorem billed :
    let A := statement h v o
    A.lines.gross P w ≤ 10*((↑(2^g:ℕ):ℝ)*w)+2*P.M*(rate C*(2^g*w):ℕ)+
      price C.localRules*A.more := by
  have a := (depot C p τ w).main h v (tree C) o
  rw [← amount]
  exact a

end Hardware

end AtgCheck.TagRoute
