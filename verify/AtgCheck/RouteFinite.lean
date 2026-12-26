import AtgCheck.RouteChecks

/-! Lemma 17.1, finite version. No implementation of a routed
program, physical placement, degeneration, or length inequality is
assumed here. Each is constructed from the original product. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}
variable {T : Labels (Letters r t)}

namespace Script
variable [Fintype J] [Fintype K] [Fintype A] (D : Script B A V T)
open AtgCheck.Laurent
variable {j a e p : ℕ} {M H : ℝ}

def Certified (single : Bool) (s H : ℝ) (w : V → ℂ) : Prop :=
  ∃ z : AtgCheck.Transfer.Certificate
      (Bound (T.bundle (height s (B.memory A).total)).layout)
      ((D.product single).output w)
      (Plan.ideal (F:=B.plan A T) T s - gain s) V,
    z.Fits (2*(r+t)+2) (Fintype.card (B.Store A) * Scheme.Volume (D.product single).stages) H

variable [Nonempty K] [Nonempty A]

theorem two_phase (hs : 3 ≤ s) (hM : 1 ≤ M) (big : 1 ≤ fraction M * s)
    (ok : B.Both A T M s) (small : D.Small s) (reg : B.Regular s j a e p)
    (split : loss J j a e p ≤ fraction M * (B.memory A).D)
    (w : V → ℂ) (norm : ∀ i, ‖w i‖ ≤ H) : D.Certified false s H w := by
  have g := ok.chart hs hM big
  have h := D.implements g small rfl
    (cost:=(B.plan A T).length M s) (B.all_charge _ rfl).le
  exact Plan.two_phase h hM hs big (ok.valid hs) ((reg.loss_bound T A).trans split)
    (D.all_assignments g small reg) (D.inner g small) w norm

theorem one_phase (hs : 3 ≤ s) (big : 1 ≤ fractionB c * s)
    (ok : B.Alone A T c s) (small : D.Small s) (reg : B.Regular s j a e p)
    (split : loss J j a e p ≤ fractionB c * (B.memory A).D)
    (w : V → ℂ) (norm : ∀ i, ‖w i‖ ≤ H) : D.Certified true s H w := by
  have g := ok.chart hs
  have h := D.implements g small rfl
    (cost:=(B.plan A T).lengthB s) (B.only_charge _ rfl ok.noE ok.noF).le
  exact Plan.one_phase h hs big (ok.valid hs)
    ((error_B _).trans ((reg.loss_bound T A).trans split))
    (D.all_assignments g small reg) (D.inner g small) w norm

end Script
end Bank
end AtgCheck.Route
