import AtgCheck.TagRouteEncodingBound

/-! Each evolving action is an explicit weighted substitution. The empty chain and the adjacent-endpoint operation realize any finite run. -/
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

namespace Stage.Action
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} (A : S.Action)

def operation (h : A.admits) : Step p (∀ i, Y i) where
  Cut := A.Paths
  op a := (A.batch a.1).fusion.all
  pins a x := (A.batch a.1).fusion.ports ((A.batch a.1).localPins a.2 x)
  coeff := A.data
  old a := (S.tally a.1).exponent
  charge := h

lemma initial (h : A.admits) : (A.operation h).exact = S.value :=
  funext A.exact

lemma final (h : A.admits) : (A.operation h).sum = A.grow.value := by
  funext x
  rw [Step.group]
  exact A.kept x

end Stage.Action

namespace Chain
variable (T : Chain p X l) (D : Step p X)

def nil (p : Parameters) (f : X → ℚ) : Chain p X 0 where
  state _ := f
  run i := Fin.elim0 i
  before i := Fin.elim0 i
  after i := Fin.elim0 i

def snoc (h : T.state l = D.exact) : Chain p X (l+1) where
  state i := if i ≤ l then T.state i else D.sum
  run := Fin.snoc T.run D
  before i := by
    induction i using Fin.lastCases with
    | last => simpa using h
    | cast i => simp [i.isLt.le,T.before i]
  after i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      have w := T.after i
      have z : i.val + 1 ≤ l := i.isLt
      simp [z,w]

end Chain
end Digit

end AtgCheck.TagRoute
