import AtgCheck.TagRouteAdvice

/-! All ball sizes use a common block power. Its threshold may depend on precision. All site capacities, count limits and the ordinary-code transmission bound are fixed first. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

variable [Fintype E]
open scoped Pointwise

open Templates Paper
variable [Fintype X] {s r m H L : ℕ}

def Shelf (h q s m L H : ℕ) (ρ : ℝ) :=
  ∀ a b c : Fin (s+1), Nontrivial (Fin a.val) →
    Offers (Fin a.val) (Fin b.val) (Fin c.val) h q s m L H ρ

theorem shelf (h q s : ℕ) (pos : 0 < ρ) (small : ρ ≤ 1) (L H : ℕ) :
    ∀ᶠ m : ℕ in atTop, Shelf h q s m L H ρ := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  apply eventually_all.mpr
  intro c
  by_cases k : Nontrivial (Fin a.val)
  · filter_upwards [fixed (X:=Fin a.val) (D:=Fin b.val) (E:=Fin c.val) h q s pos small L H]
      with m f _
    exact f
  exact Eventually.of_forall fun _ e => (k e).elim

structure Ready (h q s m L H : ℕ) (C ρ : ℝ) : Prop where
  power : 0 < m
  code : C*Codes.base m ρ ≤ m/(2*(h:ℝ))
  table : Shelf h q s m L H ρ

theorem ready (q s L H : ℕ) {C : ℝ} (c : 1 ≤ C) (a : 0 < h) :
    ∀ᶠ m : ℕ in atTop, Ready h q s m L H C (Codes.fee C h) := by
  filter_upwards [shelf h q s (Codes.fee_pos c a) (Codes.fee_le c a) L H,
    Codes.eventual c a,eventually_gt_atTop 0] with m t d g
  exact ⟨g,d,t⟩

theorem Ready.book [Nontrivial X] {C : ℝ} (r : Ready h q s m L H C ρ)
    (u : Fintype.card X ≤ s) (v : Fintype.card D ≤ s) (w : Fintype.card E ≤ s)
    {T : Picture (Chart.Id D) (Chart.Id E)}
    (room : T.Room q s) (bad : T.Failed (Chart.view B) h) :
    ∃ G : T.Book q m, G.Sound (Chart.view B) s L H ρ := by
  have a : Nontrivial (Chart.Id X) :=
    (Chart.label X).injective.nontrivial
  exact compile (r.table ⟨_,Nat.lt_succ_of_le u⟩ ⟨_,Nat.lt_succ_of_le v⟩
    ⟨_,Nat.lt_succ_of_le w⟩ a (Chart.view B) T room bad)

end Picture
end Motif

end AtgCheck.TagRoute
