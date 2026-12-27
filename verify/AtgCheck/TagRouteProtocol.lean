import AtgCheck.TagRouteFramed

/-! The finite tagged decomposition. There is one stage shared by every cell and every input assignment. The spectral class and exponent use only public fields. -/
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

variable {cost B₀ c U : ℕ}

def publish (D : S.Display β) (B : Budget p l) := fun z => B.allow (D.record z)
abbrev Output (D : S.Display β) (B : Budget p l) := D.Outputs (publish D B)
def discard (D : S.Display β) (B : Budget p l) (z : Output D B) := B.discard (D.record z.val)

def logHist (J : Type) [Fintype J] (g w cost l : ℕ) :=
  Digit.Stage.size (Fintype.card J * 2^g) g cost w l

structure Protocol (H : History axis m S) (D : S.Display β) (B : Budget p l)
    (cost B₀ c U : ℕ) : Prop where
  stage : Program axis p I J g w cost m H
  radius : B.reserve = Fintype.card I * (Fintype.card J * Fintype.card Z)
  amount : U = Hardware.Rates.volume I J g w
  volume : p.U = U
  registered : D.agrees (publish D B)
  settled : H.settled D B
  buffers : l*m ≤ B₀*size J g w
  bits : logHist J g w cost l ≤ size J g w
  fee : Fintype.card I * (2*(k:ℝ)*logHist J g w cost l) ≤ p.U/(2*(B.M:ℝ))
  limits : (↑((B₀+1)*Hardware.Rates.volume I J g w:ℕ):ℝ) ≤ p.b*p.U
  margin : Digit.Chain.safe p l U c

namespace Protocol
variable {H : History axis m S} {D : S.Display β} {B : Budget p l}
  (R : Protocol H D B cost B₀ c U)
include R

lemma run : Digit.Stage.Runs target S := R.stage.execute R.buffers R.bits R.limits

theorem split :
    ∃ G : (I → Row J Z g w) → ℤ, ∃ L : (I → Row J Z g w) → ℚ,
    (∀ x, (tensor x:ℚ) = (2:ℚ)^(c*U) * G x + L x +
       ∑ z : Output D B, (2:ℚ)^D.power (publish D B) z *
         ∏ i, (D.tensor z.val i (x i):ℚ)) ∧
      ∀ x, |L x| ≤ (2:ℚ)^(-((c*U:ℕ):ℤ)) :=
  D.split R.run R.margin (publish D B) R.registered

lemma accepted (h : S.Plan) (pass : (D.record (D.issue h)).accepts p) :
    D.valid (publish D B) (D.issue h) := ⟨D.bounded h,pass,R.registered h pass⟩

omit R [Fintype Z] [Fintype J] in
lemma retained (z : Output D B) (a : ¬ discard D B z) :
    B.transport (D.record z.val) ≤ 12*p.U ∧
    B.volume (D.record z.val) ≤ 100*p.U := B.retained _ z.property.2.2 a


omit R [Fintype Z] [Fintype J] in
lemma descriptors : Fintype.card (Output D B) ≤ 2^(Fintype.card I * (4*(l+1)*β)) :=
  D.terms (publish D B)

omit R [Fintype Z] [Fintype J] in
lemma increment (z : Output D B) :
    |D.power (publish D B) z| ≤ (l*(p.slope*p.mass):ℕ) :=
  D.level (publish D B) z

end Protocol
end Call

end AtgCheck.TagRoute
