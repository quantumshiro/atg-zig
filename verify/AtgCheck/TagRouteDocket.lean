import AtgCheck.TagRouteUnits

/-! One parent with a real addressed order, rule and choices at arbitrary numerical rates. A separate exact statement supplies the public accounting. -/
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
variable {C : ClockFor K} {M d m : ℕ}

structure Docket (C : ClockFor K) (L H g w : ℕ) where
  rule : Rule W g
  tags : Order g
  layout : (C.spec.atHeight g w).Good (K.layout rule tags)
  valid : C.localRules.Valid (C.spec.atHeight g w)
  table : C.localRules.Plan w L H
  choices : (family C rule tags w).Choices table

namespace Docket
variable (A : Docket C L H g w)

def result : Statement := statement A.layout A.valid A.choices

theorem main : A.result.lines.gross P w ≤ 10*↑(2^g*w:ℕ)+2*P.M*(rate C*(2^g*w):ℕ)+
      price C.localRules*A.result.more := by
  rw [Nat.cast_mul]
  exact billed A.layout A.valid A.choices

def crosses (M d : ℕ) := Units.crossing P M d A.result.lines
def short (d : ℕ) := Units.small d w A.result.lines
def gross (M d : ℕ) := A.crosses M d + A.short d

theorem units (h : Units P M d) :
    (A.gross M d:ℝ)/d ≤ 10*↑(2^g*w:ℕ)+2*(M:ℝ)*(rate C*(2^g*w):ℕ)+
      price C.localRules*A.result.more := by
  rw [gross,Nat.cast_add,add_div,crosses,short,h.cross,h.flat,← h.radius]
  exact A.main

theorem of_runs (r : Runs C L H m g w) (p : Rule W g) (τ : Order g) :
    ∃ A : Docket C L H g w, A.rule = p ∧ A.tags = τ ∧ A.table.m = m := by
  obtain ⟨v,T,e,r⟩ := r
  obtain ⟨b,⟨o⟩,_⟩ := r p τ
  exact ⟨⟨p,τ,b,v,T,o⟩,rfl,rfl,e⟩

end Docket
end Hardware

end AtgCheck.TagRoute
