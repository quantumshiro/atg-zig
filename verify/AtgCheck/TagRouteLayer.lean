import AtgCheck.TagRouteClose

/-! Construct a §14 layer from one §13 run under arbitrary signed exterior wiring. The layer uses only the valid descriptor set and its exact integral tensor product. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open StageDescent

structure Exterior (w : Window) (X Z : Type) where
  Path : Type
  Desc : Type
  [paths : Fintype Path]
  [desc : Fintype Desc]
  owner : Path → Desc
  old : Desc → ℤ
  sign : Path → X → ℤ
  pins : Path → X → Z
  count : Fintype.card Path ≤ 2^w.bits
  unit (i x) : Coeff 0 (sign i x)

attribute [instance] Exterior.paths Exterior.desc

lemma integral (d : ℤ) : TensorRate.Copy.Grid 2 0 (d:ℝ) := ⟨d,by simp⟩

lemma size_of_coeff {d : ℤ} (hd : Coeff 0 d) : ‖(d:ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  have e : |(d:ℚ)| ≤ 1 := by simpa using hd.bound
  exact_mod_cast (show |d| ≤ 1 by exact_mod_cast e)

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

variable {w : Window} {f : (∀ i, Y i) → ℤ}

def layer (E : Exterior w X (∀ i, Y i)) (unit : ∀ y, Coeff 0 (f y))
    (run : Runs (fun y => (f y:ℚ)) S) (safe : Chain.safe p l w.U w.c)
    (ok : D.Code → Prop) (a : D.agrees ok) (flag : E.Desc → D.Outputs ok → Bool) :
    Layer X w where
  Path := E.Path
  Desc := E.Desc
  Setting := D.Outputs ok
  owner := E.owner
  exponent := E.old
  increment _ := D.power ok
  discard := flag
  old i x := ↑(E.sign i x * f (E.pins i x))
  output i z x := ↑(E.sign i x * D.product z.val (E.pins i x))
  count := E.count
  integral _ _ := integral _
  unit i x := size_of_coeff (by rw [Int.cast_mul]; exact (E.unit i x).mul (unit _))
  after _ _ _ := integral _
  routing i x := by
    rw [Int.cast_mul]
    simpa using D.factored run safe ok a (E.pins i x) (E.sign i x) (E.unit i x)

end Stage.Display
end Digit

end AtgCheck.TagRoute
