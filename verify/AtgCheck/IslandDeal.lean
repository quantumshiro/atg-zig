import AtgCheck.IslandWidth
import AtgCheck.IslandCost
import AtgCheck.StageDescentDeal
import AtgCheck.TagSize

/-! Sorting and dealing gives one cap for all cells, without changing
the tensor product, the settings or the elementary factor permutation. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open StageDescent.Deal
variable {d r L peak : ℕ}

def place (f : Fin (d*r) → ℕ) : (Fin r × Fin d) ≃ Fin (d*r) :=
  (Equiv.prodComm ..).trans (finProdFinEquiv.trans (order f))

def labels {B X : Type} (f : Fin (d*r) → ℕ) (old : Fin (d*r) × B ≃ X) :
    (Fin r × Fin d) × B ≃ X := (Equiv.prodCongr (place f) (Equiv.refl B)).trans old

def combined (f : Fin (d*r) → ℕ) (j : Fin r) := ∑ k : Fin d, f (place f (j,k))

theorem cyclic (f : Fin (d*r) → ℕ) (j : Fin r) :
    combined f j = load (desc f) d r j.val := by
  rw [combined,load,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  let z : Fin (d*r) := finProdFinEquiv (k,j)
  have e : z.val = k.val*r+j.val := by
    rw [show z = finProdFinEquiv (k,j) from rfl,finProdFinEquiv_apply_val]
    dsimp
    ring
  rw [←e,desc,dif_pos z.isLt]
  rfl

def limit (L r : ℕ) := 2*L/r

theorem fixed (f : Fin (d*r) → ℕ) (hr : 0<r)
    (cost : ∑ i, f i ≤ L) (top : ∀ i, f i ≤ peak) (fits : r*peak ≤ L) (j : Fin r) :
    combined f j ≤ limit L r := by
  have bound : desc f 0 ≤ peak := by unfold desc; split;exact top _;omega
  rw [cyclic,limit,Nat.le_div_iff_mul_le hr,mul_comm]
  exact (above_average f j.val).trans (by
    have := (Nat.mul_le_mul_left r bound).trans fits
    omega)

theorem same {R : Type} [CommMonoid R] (f : Fin (d*r) → ℕ) (v : Fin (d*r) → R) :
    ∏ j, ∏ k, v (place f (j,k)) = ∏ i, v i := by
  rw [←(place f).prod_comp v,Fintype.prod_prod_type]

theorem uniform {i : ℕ} (cost : peak ≤ L)
    (f : Fin (width i L peak * groups i L peak) → ℕ)
    (sum : ∑ t, f t ≤ L) (top : ∀ t, f t ≤ peak) :
    (∀ j, combined f j ≤ limit L (groups i L peak)) ∧
    groups i L peak * limit L (groups i L peak) ≤ 2*L :=
  ⟨fixed f (by unfold groups;positivity) sum top (balance cost i),Nat.mul_div_le ..⟩

end AtgCheck.Islands
