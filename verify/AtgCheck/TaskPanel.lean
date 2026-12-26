import AtgCheck.TaskRelay
import AtgCheck.RoundLimits

/-! One output entry of the signed exterior sum in Lemma 10.1.
A term index records an exterior setting, an accepted public/local
setting and one summand of the linear map. No cancellation takes
place in the unsigned contraction. -/
noncomputable section
namespace AtgCheck.Tasks.Panel
open Finset
open scoped Classical

structure Block where
  P : Type
  X : Type
  T : Type
  bits : ℕ
  [positions : Fintype P]
  [processors : Fintype T]
  ports : Ports P X (Fin bits) T
  input : X → Bool
  keys : List Key
  covers : ports.Covers keys

attribute [instance] Block.positions Block.processors
namespace Block
variable (b : Block)
abbrev Wire := Fin b.bits → Bool
def run (w : b.Wire) := ∏ t, b.ports.perTask b.keys b.input w t
theorem run_eq (w : b.Wire) : b.run w = b.ports.value b.input w :=
  b.ports.realizes b.covers b.input w
theorem unit (w : b.Wire) : |b.run w| ≤ 1 := by
  rw [run_eq]
  exact b.ports.bounded _ _
def signed := ∑ w, b.run w
def paths := ∑ w, |b.run w|
theorem nonneg : 0 ≤ b.paths := sum_nonneg fun _ _ => abs_nonneg _
theorem count : b.paths ≤ (2:ℤ)^b.bits := by
  simpa [paths,Wire, Fintype.card_fun] using
    sum_le_card_nsmul univ (fun w => |b.run w|) 1 (fun w _ => b.unit w)
end Block

variable {B I : Type}
structure Term (B : Type) where
  block : B → Block
  negative : Bool
  exponent : ℤ

namespace Term
variable [Fintype B] (t : Term B)
abbrev Wire := (b : B) → (t.block b).Wire
def sign : ℤ := if t.negative then -1 else 1
def path (w : t.Wire) := t.sign * ∏ b, (t.block b).run (w b)
def integer := t.sign * ∏ b, (t.block b).signed
def signed := (2:ℚ)^t.exponent * (t.integer:ℚ)
def population := ∏ b, (t.block b).paths
def width := ∑ b, (t.block b).bits

theorem flatten : t.integer = ∑ w, t.path w := by
  simp only [integer,Block.signed,Fintype.prod_sum,path,mul_sum]

theorem magnitude (w : t.Wire) :
    |t.path w| = ∏ b, |(t.block b).run (w b)| := by
  rw [path,abs_mul,abs_prod]
  simp [sign, apply_ite abs]

theorem expand : t.population = ∑ w, |t.path w| := by
  simp only [magnitude,population,Block.paths,Fintype.prod_sum]

theorem unit (w : t.Wire) : |t.path w| ≤ 1 := by
  rw [magnitude]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun b _ => (t.block b).unit (w b))

theorem paths :
    t.population = ((univ.filter (fun w => t.path w ≠ 0)).card:ℤ) := by
  rw [expand,card_filter]
  push_cast
  apply sum_congr rfl
  intro w _
  have l := t.unit w
  by_cases h : t.path w = 0
  · simp [h]
  simp only [ne_eq,h,not_false_eq_true,if_true]
  exact le_antisymm l (by have := abs_pos.mpr h; omega)

theorem cost : t.population ≤ (2:ℤ)^t.width := by
  rw [population,width,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod (fun b _ => (t.block b).nonneg) (fun b _ => (t.block b).count)

end Term
end AtgCheck.Tasks.Panel
