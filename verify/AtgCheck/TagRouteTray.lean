import AtgCheck.TagRouteInput

/-! A simultaneous substitution in every cell. The tray has one position per copy, and charges q times its power when a correction is used. Both cutoffs are independent. -/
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

structure Tray (p : Parameters) where
  Index : Type
  [finite : Fintype Index]
  block : Index → Strip p
  mass : (∑ i, (block i).w) ≤ p.mass

attribute [instance] Tray.finite


namespace Tray
variable (Z : Tray p)

abbrev Input := ∀ i, (Z.block i).Pin
abbrev Word := ∀ i, (Z.block i).Letter
abbrev Flags := Z.Index → Bool

def charge (f : Z.Flags) := ∑ i, if f i then (Z.block i).size else 0
def test (f : Z.Flags) := (Z.charge f:ℝ) ≤ p.δ*p.U
def low (w : Z.Word) := ∑ i, (Z.block i).low (w i)
def high (w : Z.Word) := ∑ i, (Z.block i).high (w i)
def sumPower (w : Z.Word) := ∑ i, (Z.block i).shift (w i)
def sumBits (w : Z.Word) (x : Z.Input) := ∏ i, (Z.block i).entry (w i) (x i)

def threshold (p : Parameters) (j : ℤ) := p.bottom ≤ j ∧ j < p.z

def keep (w : Z.Word) := (Z.low w:ℝ) ≤ p.δ*p.U ∧ (Z.high w:ℝ) ≤ p.δ*p.U

def output (j : ℤ) (w : Z.Word) (x : Z.Input) : ℚ :=
  if threshold (p:=p) j ∧ Z.keep w then (2:ℚ)^(j+Z.sumPower w) * Z.sumBits w x else 0

def path (j : ℤ) (x : Z.Input) : Path p where
  I := Z.Index
  w i := (Z.block i).w
  fee i := (Z.block i).fee
  j := j
  demand i := (Z.block i).demand (x i)
  z i := (Z.block i).channel false false (x i)
  G i := (Z.block i).channel false true (x i)
  l i := (Z.block i).channel true false (x i)
  pw i := (Z.block i).positive
  positive i := Nat.cast_pos.mpr (Z.block i).nonzero
  cap i := (Z.block i).cap
  mass := Z.mass
  integral i := (Z.block i).integral (x i)
  row i := (Z.block i).digits (x i)

lemma agrees (j : ℤ) (x : Z.Input) : (Z.path j x).fits = Z.test := by
  ext f
  simp [path,Path.fits,test,charge,Strip.size,apply_ite]
  rfl

lemma exponent_bound (w : Z.Word) : |Z.sumPower w| ≤ (p.slope * p.mass : ℕ) := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (s:=univ)
    (fun i _ => (Z.block i).literal (w i))) ?_)
  rw [← Nat.cast_sum,← mul_sum]
  exact_mod_cast Nat.mul_le_mul_left _ Z.mass

lemma tight (j : ℤ) (w : Z.Word) (t : threshold (p:=p) j) :
    |((j+Z.sumPower w:ℤ):ℝ)| ≤ p.constant*p.U := by
  have a := Int.ceil_le.mp t.1
  have b : (j:ℝ) < p.z := by exact_mod_cast t.2
  have old : |(j:ℝ)| ≤ (2*p.b+2)*p.U :=
    abs_le.mpr ⟨by linarith only [a,p.level],by linarith only [b,p.level,p.u,p.volume]⟩
  have e : |((Z.sumPower w):ℝ)| ≤ (p.slope:ℝ)*p.mass := by exact_mod_cast Z.exponent_bound w
  rw [Int.cast_add,Parameters.constant]
  refine (abs_add_le ..).trans ((add_le_add old e).trans ?_)
  unfold Parameters.mass
  linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le p.volume.le)
    (Nat.cast_nonneg (α:=ℝ) p.slope)]

end Tray
end Digit

end AtgCheck.TagRoute
