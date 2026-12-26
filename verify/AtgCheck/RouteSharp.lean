import AtgCheck.RouteHypotheses

/-! Lemma 17.1 for arbitrary input matrices. Explicit finite
thresholds suffice. The result concerns the circuit on its original
coordinates and the actual whole-plane price of the target. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Space
variable (S : Space J K) {r t : ℕ} {T : Labels (Letters r t)} {single : Bool}
open AtgCheck.Laurent TensorRate.Copy
variable [Fintype J] {j a e p : ℕ} {M H : ℝ}

structure Growth (S : Space J K) (j a e p : ℕ) (s : ℝ) : Prop where
  large : (3:ℝ) ≤ j
  scale : s ≤ (j:ℝ)^e
  count : (Fintype.card J:ℝ)+2 ≤ (j:ℝ)^a
  primes : S.Smooth (j^p)

theorem Growth.install {S : Space J K} (g : S.Growth j a e p s) :
    ∃ q : Pick S, q.bank.Regular s j a e p := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mp (show (0:ℝ)<j by linarith [g.large])
  obtain ⟨q,ctrl,fol⟩ := S.choose (by positivity) (L:=j^radices a e) (by positivity) g.primes
  exact ⟨q,g.large,g.scale,g.count,ctrl,fol⟩

def target (A : Type) (T : Labels (Letters r t)) (s : ℝ) :=
  T.bundle (height s (S.N A))

def price (A : Type) (T : Labels (Letters r t)) (s : ℝ) :=
  P (tensorObj (S.target A T s).layout ((S.target A T s).Y ℂ))

namespace Presentation
variable {S} (D : Presentation S A T) [Fintype K] [Fintype A]

def Certified (s H : ℝ) :=
  ∃ z : AtgCheck.Transfer.Certificate (Bound (S.target A T s).layout) D.tensor
      (S.price A T s - gain s) D.Variables,
    z.Fits (2*(r+t)+2) (mass (Fintype.card (S.Store A)) (r+t)) H

theorem finite_variables : Finite D.Variables := by unfold Variables;infer_instance

variable [Nonempty K] [Nonempty A]

lemma recover (q : Pick S) (h : D.Rules single)
    (cert : (D.script q single).Certified single s H (D.assigned single)) :
    D.Certified s H := by
  have obj : Plan.ideal (F:=q.bank.plan A T) T s = S.price A T s := by
    exact congrArg (fun n => P (tensorObj (T.bundle (height s n)).layout
      ((T.bundle (height s n)).Y ℂ))) q.size
  unfold Script.Certified at cert
  rw [D.restored q h,q.size,obj,Scheme.Volume,
    Script.stages,Fintype.card_congr (q.store A)] at cert
  exact cert

theorem two_phase (hs : 3 ≤ s) (hM : 1 ≤ M) (big : 1 ≤ fraction M * s)
    (sizes : S.Two A T M s) (read : D.Rules false) (bounds : D.Bounds s H)
    (growth : S.Growth j a e p s) (split : loss J j a e p ≤ fraction M * S.nD) :
    D.Certified s H := by
  obtain ⟨q,reg⟩ := growth.install
  apply D.recover q read
  refine (D.script q false).two_phase hs hM big (q.both sizes) (D.small q bounds _) reg
    ?_ (D.assigned false) (D.norm bounds false)
  rw [q.controller]
  exact split

theorem one_phase (hs : 3 ≤ s) (big : 1 ≤ fractionB c * s)
    (sizes : S.One A T c s) (read : D.Rules true) (bounds : D.Bounds s H)
    (growth : S.Growth j a e p s) (split : loss J j a e p ≤ fractionB c * S.nD) :
    D.Certified s H := by
  obtain ⟨q,reg⟩ := growth.install
  apply D.recover q read
  refine (D.script q true).one_phase hs big (q.only sizes) (D.small q bounds _) reg
    ?_ (D.assigned true) (D.norm bounds true)
  rw [q.controller]
  exact split

end Presentation
end Space
end AtgCheck.Route
