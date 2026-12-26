import AtgCheck.PortSizes
import AtgCheck.MassSix

/-! Restoring the original degree in §10. Equal-port ties can be
included as local demands. Their squared-distance contribution vanishes. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]

open AtgCheck.Widths

def tie (_ : Bool × X × X) : ℝ := 1
def endpoints (u : Bool × X × X) (b : Bool) := if b then u.2.2 else u.2.1
def mass (_ : A × X) : ℝ := Fintype.card X / (2*(Fintype.card A:ℝ))
def arc (w : Walk X A) (u : A × X) (b : Bool) := if b then w.edge u.1 u.2 else u.2

lemma pairs_total (p : Price ℚ X) :
    D tie (fun t => Stamp.distOn p (endpoints t)) =
      2*(Fintype.card X:ℝ)^2 * spread p := by
  simp only [D,tie,Stamp.distOn,endpoints,↓reduceIte,Bool.false_eq_true,one_mul,
    Fintype.sum_prod_type,Fintype.sum_bool,spread,hop]
  rw [sq,mul_assoc,mul_assoc,Fintype.card_mul_expect,mul_sum]
  simp only [Fintype.card_mul_expect]
  ring

lemma arcs_total [Nonempty A] (w : Walk X A) (p : Price ℚ X) :
    D mass (fun b => Stamp.distOn p (arc w b)) =
      (Fintype.card X:ℝ)^2/2 * cost w p := by
  simp only [D,mass,Stamp.distOn,arc,↓reduceIte,Bool.false_eq_true,Fintype.sum_prod_type,
    ← mul_sum]
  have h : (Fintype.card A:ℝ)*Fintype.card X*cost w p =
      ∑ a, ∑ x, p.d x (w.edge a x)^2 := by
    rw [mul_assoc,mul_left_comm,cost,Fintype.card_mul_expect,mul_sum]
    simp only [move,hop,Fintype.card_mul_expect]
  rw [← h]
  have hp : (0:ℝ) < Fintype.card A := by positivity
  field_simp

theorem ties [Nonempty A] {w : Walk X A} {c : ℝ} (h : Bound w c) :
    MetricBound tie mass endpoints (arc w) (4*c) := by
  intro p
  rw [pairs_total,arcs_total]
  have a := mul_le_mul_of_nonneg_left (h p)
    (show 0 ≤ 2*(Fintype.card X:ℝ)^2 by positivity)
  linarith

theorem supply [Nonempty A] [Nonempty X] {w : Walk X A} {c : ℝ} (h : Bound w c)
    (loop : Loopless w) (hc : 0<c) :
    ∃ (d : ℕ) (r s : ℚ), 0 < d ∧ 0 < r ∧ r < s ∧ (s:ℝ)^2 < 8*c ∧
    (net (mass (X:=X) (A:=A)) d r).Finite ∧ ∀ x : Bool × X × X → ℝ, (∀ i, 0≤x i) →
      Implements endpoints (up d (normalized tie x)) (arc w) (net mass d r) := by
  let _ : Nontrivial X := ⟨w.edge (Classical.arbitrary A) (Classical.arbitrary X),
    Classical.arbitrary X,loop _ _⟩
  exact template (by intro i;exact one_pos)
    (by intro i; unfold mass; positivity) (by positivity) (by linarith) _ _ (ties h)

end AtgCheck.Poincare
