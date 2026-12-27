import AtgCheck.TagRouteFiber

/-! Apply Lemma 9.2 once to the entire simultaneous contraction. The outer settings can include address choices, previous histograms and cut indices. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

structure Step (p : Parameters) (X : Type) where
  Cut : Type
  [finite : Fintype Cut]
  op : Cut → Blocks p
  pins (i : Cut) : X → (op i).Input
  coeff : Cut → X → ℤ
  old : Cut → ℤ
  charge (x : X) : (∑ i, |(coeff i x:ℝ)|) ≤ 2^(p.b*p.U)

attribute [instance] Step.finite

namespace Step
variable (S : Step p X)

abbrev Order := Σ i, (S.op i).Code
def exact (x : X) :=
  ∑ i, (S.coeff i x:ℚ) * ((S.op i).tray.path (S.old i) (S.pins i x)).exactValue

def test (h : S.Order) := (S.op h.1).test (S.old h.1) h.2
def shift (h : S.Order) := S.old h.1 + (S.op h.1).shift h.2
def weight (h : S.Order) (x : X) := S.coeff h.1 x * (S.op h.1).weight h.2 (S.pins h.1 x)

def sum (x : X) :=
  ∑ h : S.Order, if S.test h then (2:ℚ)^S.shift h * S.weight h x else 0

lemma group (x : X) : S.sum x =
    ∑ i, (S.coeff i x:ℚ) * ((S.op i).tray.path (S.old i) (S.pins i x)).kept := by
  rw [sum,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Blocks.expand,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  by_cases h' : (S.op i).test (S.old i) h <;>
    simp [test,shift,weight,Blocks.term,h']
  ring

theorem near (x : X) : Near p.z (S.exact x) (S.sum x) := by
  rw [group]
  exact substitution (fun i => (S.op i).tray.path (S.old i) (S.pins i x))
    (fun i => S.coeff i x) (S.charge x)

lemma bound {h : S.Order} (t : S.test h) (x : X) (e : S.weight h x ≠ 0) :
    |(S.shift h:ℝ)| ≤ p.constant*p.U := by
  have ne := right_ne_zero_of_mul e
  apply (S.op h.1).tight (x:=S.pins h.1 x) (j:=S.old h.1) (h:=h.2)
  change (S.op h.1).test (S.old h.1) h.2 at t
  rw [Blocks.term,if_pos t]
  exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr ne)

end Step
end Digit

end AtgCheck.TagRoute
