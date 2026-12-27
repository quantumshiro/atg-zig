import AtgCheck.TagRouteDynamics

/-! Replace the order history by one public packet per cell. Totals supplied by the length and packing circuits augment the exact prefix record without changing any numerical test. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Totals where
  gross : ℕ
  cross : ℕ
  short : ℕ
  enabled : ℕ

def Meter.report (R : Meter l) (t : Totals) : Meter l :=
  {R with gross := t.gross, cross := t.cross, short := t.short, enabled := t.enabled}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage
variable [Fintype I] {Y : I → Type} (S : Stage p Y l)

structure Display (b : ℕ) where
  cost (i : I) : S.Hist i → Totals
  fits (i : I) (h : S.Hist i) : ((S.meter i h).report (cost i h)).small b

namespace Display
variable {S} {b : ℕ} (D : S.Display b)

def cells (i : I) : Cell where
  Pane := Y i
  History := S.Hist i
  Record := Meter.Packet l b
  record h := ((S.meter i h).report (D.cost i h)).pack (D.fits i h)
  read := S.read i

abbrev Code := Cell.Descriptor D.cells
def issue (h : S.Plan) : D.Code := Cell.code D.cells h
def localRecord (z : D.Code) (i : I) := Meter.read (l:=l) (b:=b) (z i)
def record (z : D.Code) := Meter.join (D.localRecord z)
def tensor (z : D.Code) (i : I) (x : Y i) := (D.cells i).total (z i) x

lemma decode (h : S.Plan) (i : I) :
    D.localRecord (D.issue h) i = (S.meter i (h i)).report (D.cost i (h i)) :=
  Meter.roundTrip _ (D.fits i (h i))

lemma join (h : S.Plan) :
    D.record (D.issue h) =
    Meter.join (fun i => (S.meter i (h i)).report (D.cost i (h i))) :=
  congrArg Meter.join (funext (D.decode h))

lemma bounded (h : S.Plan) : (D.record (D.issue h)).bounded p := by
  rw [D.join]
  exact S.bounded h

lemma amount (h : S.Plan) : (D.record (D.issue h)).scalar p = (S.tally h).scalar p := by
  rw [D.join]
  rfl

end Display
end Stage
end Digit

end AtgCheck.TagRoute
