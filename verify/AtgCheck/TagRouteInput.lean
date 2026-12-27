import AtgCheck.TagRouteStrip

/-! Actual bounded-ball books give signed digit alphabets. Their cap, exponent bound and substitution window coincide exactly with the weighted-cutoff parameters. -/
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

namespace Input
open Motif Motif.Picture
variable {D E : Type} [Fintype D] [Fintype E] [Fintype X]
  {q s m : ℕ} {T : Picture D E} {B : Ball X D E} {G : T.Book q m}

structure Fits (p : Parameters) (G : T.Book q m) (B : Ball X D E) (s : ℕ) (ρ : ℝ) : Prop where
  sound : G.Sound B s p.lowRate p.highRate ρ
  margin : Picture.margin q s = p.M
  positive : 0 < m
  fee : 0 < q
  cap : (q:ℝ) ≤ p.q

namespace Fits
variable (a : Fits p G B s ρ)

def table (z : G.Token) (y : T.Target q m) := Classical.choose (a.sound.int z y)

lemma cast (z : G.Token) (y : T.Target q m) : (a.table z y : ℚ) = G.data z y :=
  (Classical.choose_spec (a.sound.int z y)).symm

def strip : Strip p where
  Pin := T.Target q m
  Glyph u v := (G.pick u v).Sym
  power u v := (G.pick u v).power
  data u v i := a.table ⟨(u,v),i⟩
  w := m
  fee := q
  demand := T.task q m
  positive := a.positive
  nonzero := a.fee
  cap := a.cap
  ceiling u v i := by
    rw [Parameters.slope,← a.margin]
    exact a.sound.exponents u v i
  integral := coeff
  double := inferInstanceAs (IsEmpty Empty)
  digits y := by
    simp only [cast,Book.data]
    rw [← a.margin]
    exact a.sound.digits y

lemma weight (z : G.Token) :
    a.strip.low z = G.chargeLo z ∧ a.strip.high z = G.chargeHi z ∧
    a.strip.shift z = G.shift z := ⟨rfl,rfl,rfl⟩

end Fits
end Input
end Digit

end AtgCheck.TagRoute
