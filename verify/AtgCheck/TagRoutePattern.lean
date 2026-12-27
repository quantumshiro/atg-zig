import AtgCheck.TagRouteJoinPins

/-! Interface between digit rows and their physical endpoints. The matrix for a simultaneous ordered word is the product of the individual local maps. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {T : Tray p} {op : Blocks p}

structure Pattern (k : ℕ) (Q : Strip p) where
  target : Cable k
  read : target.Pins → Q.Pin
  bits (x : target.Pins) : (target.delta x:ℚ) = Q.demand (read x)
  stock : Q.Letter → Cable k
  sign (w) : Table target.Pins (stock w).Pins
  signed : ∀ w z, |sign w z| ≤ 1
  closed : ∀ w x, eval (sign w) (stock w).delta x = Q.entry w (read x)

def Pattern.situated {Q : Strip p} (R : Pattern k Q) (φ : Euc.Space k →ₗᵢ[ℝ] F) :=
  ∀ w, ((R.target.layout φ).prod ((R.stock w).layout φ)).Pure (value (R.sign w))

structure Plates (k : ℕ) (T : Tray p) where
  row (i) : Pattern k (T.block i)

namespace Plates
variable (R : Plates k T)

def target := Cable.bundle (fun i => (R.row i).target)
def stock (w : T.Word) := Cable.bundle (fun i => (R.row i).stock (w i))
def read (x : R.target.Pins) : T.Input :=
  fun i => (R.row i).read (Cable.unfoldPins (fun j => (R.row j).target) x i)
def sign (w : T.Word) : Table R.target.Pins (R.stock w).Pins := fun z =>
  ∏ i, (R.row i).sign (w i)
    (Cable.unfoldPins (fun j => (R.row j).target) z.1 i,
    Cable.unfoldPins (fun j => (R.row j).stock (w j)) z.2 i)

lemma bits (x : R.target.Pins) :
    (R.target.delta x:ℚ) = ∏ i, (T.block i).demand (R.read x i) := by
  have h := Cable.pieces (fun i => (R.row i).target) x
  change R.target.delta x = _ at h
  rw [h,Int.cast_prod]
  exact prod_congr rfl fun i _ => (R.row i).bits _

lemma closed (w : T.Word) (x : R.target.Pins) :
    eval (R.sign w) (R.stock w).delta x = T.sumBits w (R.read x) := by
  let v := Cable.unfoldPins (fun j => (R.row j).target) x
  have a := Cable.contract (fun i => (R.row i).stock (w i))
    (fun i y => (R.row i).sign (w i) (v i,y))
  rw [eval]
  simp_rw [mul_comm _ ((R.stock w).delta _)]
  refine a.trans (prod_congr rfl fun i _ => ?_)
  simp_rw [mul_comm ((R.row i).stock (w i) |>.delta _) _]
  exact (R.row i).closed (w i) _

lemma signed (w : T.Word) (z : R.target.Pins × (R.stock w).Pins) :
    |R.sign w z| ≤ 1 := by
  rw [sign,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => (R.row i).signed _ _)

end Plates
end Kernel

end AtgCheck.TagRoute
