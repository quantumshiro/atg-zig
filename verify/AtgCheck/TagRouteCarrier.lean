import AtgCheck.TagRouteSeed

/-! The state before one substitution. All demanded endpoints remain visible. The price counts paid links and order labels, excluding open wires. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent Digit
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {axis : Z → Fin k}
  [Fintype Z] [Fintype J] [Fintype I]
  {g w m j r β : ℕ} {p : Substitution.Parameters}
  {S : Digit.Stage p (Fleet I J g w Z) l}

structure Carrier (k : ℕ) (X : Type) where
  cable : Cable k
  body : Kernel.Table X cable.Pins
  paid : ℝ

def Carrier.close (A : Carrier k X) := Kernel.eval A.body A.cable.delta

structure History (axis : Z → Fin k) (m : ℕ)
    (S : Digit.Stage p (Fleet I J g w Z) l) where
  row (i : I) : S.Hist i → Carrier k (Row J Z g w)
  correct (i : I) (h : S.Hist i) : S.read i h = (row i h).close
  mass (i : I) (h : S.Hist i) : Kernel.mass (row i h).body (l*m)
  price {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (φ : Euc.Space k →ₗᵢ[ℝ] F) (i : I) (h : S.Hist i) :
    Frame.cost ((cell φ axis J g w).prod ((row i h).cable.layout φ))
      (Kernel.value (row i h).body) (row i h).paid

def first (axis : Z → Fin k) (p : Substitution.Parameters) (I J : Type) [Fintype I] [Fintype J]
    (g w m : ℕ) : History axis m (prepare p I J (Fin (2^g)) (Bits w) Z) where
  row _ h := ⟨live axis J g w,seed axis h,0⟩
  correct _ h := funext fun x => (seedValue axis h x).symm
  mass _ h := (Nat.zero_mul m).symm ▸ seedMass axis h
  price φ _ h := seedPlace φ axis h

namespace History
variable (H : History axis m S)

structure Round where
  patch (i : I) (h : S.Hist i) : Kernel.Patch p (H.row i h).cable
  charge (i : I) (h : S.Hist i) : (patch i h).op.Choice → ℝ
  room (i : I) (h : S.Hist i) : (patch i h).room m
  sites {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (φ : Euc.Space k →ₗᵢ[ℝ] F) (i : I) (h : S.Hist i) :
    (patch i h).situated φ
  covered {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (φ : Euc.Space k →ₗᵢ[ℝ] F) (i : I) (h : S.Hist i) (c : (patch i h).op.Choice) :
    (patch i h).covered c φ (charge i h c)
  width (h : S.Plan) :
    ∑ i, ((patch i (h i)).act (H.row i (h i)).body).sumWidth ≤ p.mass

end History
end Call

end AtgCheck.TagRoute
