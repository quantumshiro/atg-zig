import AtgCheck.FeedbackBridgeRoute

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The numerical input is a §10 path-substitution certificate,
with the same public output graph for every short exterior map.
This formulation is independent of the controller program. -/
open Tasks.Panel

structure Exterior (B : Type) where
  Pair : Type
  [finite : Fintype Pair]
  power : Pair → ℤ
  port : Pair → B
attribute [instance] Exterior.finite

namespace Exterior
variable {B X : Type} (e : Exterior B)

def value (f : B → X → ℤ) (x : X) : ℚ :=
  ∑ i, (2:ℚ)^(e.power i) * (f (e.port i) x:ℚ)

abbrev Index (p : Catalog B X) := Σ j, {i // e.power i = p.old j}

def sum (p : Catalog B X) (x : X) (r : e.Index p) :=
  (p.jobs r.1).panel (p.shift r.1) (e.port r.2.1) x

structure Fits (v bits : ℕ) : Prop where
  bound : ∀ i, |e.power i| ≤ (v:ℤ)^4
  count : Fintype.card e.Pair ≤ 2^bits

end Exterior

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D z w : ℕ}
  {u : Board frame s d t}

namespace Display
variable (y : Display u.Input frame.Index v D)

def Reduced (p : Catalog y.Port frame.Index) (z : ℕ) :=
  ∀ (e : Exterior y.Port), e.Fits v (s.m+1+y.a.bits) → ∀ x,
    Nonempty (Islands.Reduction z (e.value y.graph x) (result (e.sum p x)))

def exterior (b : Book u) (q : Word d) : Exterior y.Port where
  Pair := Main.Pair (b.run q) y.a
  power := Main.exponent (b.run q) y.a
  port := (y.main b q).pins

theorem fits (b : Book u) (q : Word d) (hv : 100*s.E+v^3 ≤ v^4) :
    (y.exterior b q).Fits v (s.m+1+y.a.bits) := by
  refine ⟨Main.exponent_bound hv,?_⟩
  change Fintype.card ((b.run q).Label × y.a.Desc) ≤ _
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (b.run q).labels.le ((Fintype.card_le_of_injective y.a.code
    y.a.code.injective).trans_eq (words _))

theorem before (b : Book u) (q : Word d) (x : frame.Index) :
    ((y.exterior b q).value y.graph x:ℝ) = (b.run q).Z y.a.value x := by
  rw [(y.main b q).pairs,Exterior.value]
  push_cast
  rfl

theorem after (p : Catalog y.Port frame.Index) (b : Book u) (q : Word d) (x : frame.Index) :
    (result ((y.exterior b q).sum p x):ℝ) = (p.plan (y.main b q)).total x :=
  p.evaluated (y.main b q) x

variable {y} {p : Catalog y.Port frame.Index}

theorem Reduced.comparison (h : y.Reduced p z) (hv : 100*s.E+v^3 ≤ v^4)
    (b : Book u) (q : Word d) (x : frame.Index) :
    Close z z (∑ j ∈ Icc (-((v:ℤ)^4)) ((v:ℤ)^4),
      (2:ℝ)^j * (y.main b q).exterior j (y.main b q).graph x)
      ((p.plan (y.main b q)).total x) := by
  obtain ⟨certificate⟩ := h _ (y.fits b q hv) x
  rw [←(y.main b q).full hv,←y.before,←y.after]
  exact Islands.bridge certificate.near

end Display

end Bridge
end AtgCheck.Feedback
