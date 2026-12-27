import AtgCheck.TagRouteControl

/-! A signed digit alphabet at the rates selected by the substitution lemma. Pin entries are arbitrary. The fourth channel, where both flags are on, has no symbols. -/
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

structure Strip (p : Parameters) where
  Pin : Type
  Glyph : Bool → Bool → Type
  [letters : ∀ a b, Fintype (Glyph a b)]
  power (a b : Bool) : Glyph a b → ℤ
  data (a b : Bool) : Glyph a b → Pin → ℤ
  w : ℕ
  fee : ℕ
  demand : Pin → ℚ
  positive : 0 < w
  nonzero : 0 < fee
  cap : (fee:ℝ) ≤ p.q
  ceiling (a b : Bool) (u : Glyph a b) : |power a b u| ≤ (p.slope*w:ℕ)
  integral (x : Pin) : Coeff 0 (demand x)
  double : IsEmpty (Glyph true true)
  digits (x : Pin) :
    let f := fun a b => ∑ i, (2:ℚ)^(power a b i) * data a b i x
    Entry p.lowRate p.highRate p.M w (demand x) (f false false) (f false true) (f true false)

attribute [instance] Strip.letters

namespace Strip
variable (B : Strip p)

def channel (a b : Bool) (x : B.Pin) :=
  ∑ i, (2:ℚ)^B.power a b i * B.data a b i x

abbrev Letter := Σ f : Bool × Bool, B.Glyph f.1 f.2
def shift (z : B.Letter) := B.power z.1.1 z.1.2 z.2
def entry (z : B.Letter) := B.data z.1.1 z.1.2 z.2
def size := B.fee*B.w
def low (z : B.Letter) := if z.1.1 then B.size else 0
def high (z : B.Letter) := if z.1.2 then B.size else 0

lemma both (x : B.Pin) : B.channel true true x = 0 :=
  sum_eq_zero fun i _ => (B.double.false i).elim

lemma channels (a b : Bool) (x : B.Pin) :
    (if a then (if b then 0 else B.channel true false x)
      else (if b then B.channel false true x else B.channel false false x)) = B.channel a b x := by
  cases a <;> cases b <;> first | rfl | exact (B.both x).symm

lemma literal (z : B.Letter) : |B.shift z| ≤ (p.slope*B.w:ℕ) :=
  B.ceiling _ _ _

end Strip
end Digit

end AtgCheck.TagRoute
