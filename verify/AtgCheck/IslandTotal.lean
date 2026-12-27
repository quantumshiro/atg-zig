import AtgCheck.IslandStage

/-! A public global cap from the total load. All the global settings
may use the same bound, regardless of which island is largest. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open StageDescent.Series
variable {h c u K l : ℕ}

def allowance (h c u K l : ℕ) := l*factor c u K/h

theorem all_caps {I : Type} [Fintype I] (b : I → Block h c u K)
    (hpos : 0<h) (room : ∑ i, (b i).load ≤ l) :
    ∑ i, (b i).cap ≤ allowance h c u K l := by
  rw [allowance,Nat.le_div_iff_mul_le hpos,mul_comm,mul_sum]
  refine (sum_le_sum fun i _ => (b i).island).trans ?_
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ room

variable {A n y m C : ℕ} {a : ℝ}

/-- The slack term is bounded before taking a floor in each graph. -/
theorem slack {I : Type} [Fintype I] (f s : I → ℕ)
    (bound : ∀ i, (f i:ℝ) ≤ s i*hp (-0.04) n)
    (size : ∑ i, s i ≤ 2*y) (ha : a ≤ 0.04) :
    (∑ i, (f i:ℝ)) ≤ 2*y*hp (-a) n := by
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul (by exact_mod_cast size) (StageDescent.power.mono (neg_le_neg ha))
    hp_pos.le (by positivity)

def mass (A n y C : ℕ) (a : ℝ) := ⌊(2+4*(C:ℝ))*D A a n y⌋₊

theorem charge {M : ℕ} {I : Type} [Fintype I] (b : I → Block h c u K)
    (hm : 0<m) (hc : 0<C) (hy : m ≤ y) (hx : e A n ≤ y) (ha : 0≤a)
    (pins : ∑ i, (b i).F ≤ 2*e A n)
    (wire : (∑ i, ((b i).W:ℝ)) ≤ M*target (C*(per y m*m)) (e A n) ⌊a*n⌋₊)
    (extra : (∑ i, ((b i).slack:ℝ)) ≤ 2*y*hp (-a) n) :
    ∑ i, (b i).load ≤ mass A n y (M*C) a := by
  have p : (∑ i, ((b i).F:ℝ)) ≤ 2*e A n := by rw [←Nat.cast_sum];exact_mod_cast pins
  have w := wire.trans (mul_le_mul_of_nonneg_left (estimate hm hc ha hy hx).2 (Nat.cast_nonneg _))
  unfold mass
  apply Nat.le_floor
  simp only [Block.load,Nat.cast_sum,Nat.cast_add,sum_add_distrib]
  rw [add_mul, D, Nat.cast_mul]
  unfold D at w
  linarith only [p,w,extra]

theorem measured (A n y C c K : ℕ) (a : ℝ) :
    let l := mass A n y C a
    (StageDescent.Series.h n:ℝ) * allowance (StageDescent.Series.h n) c n K l ≤
      D A a n y * ((2+4*(C:ℝ))*factor c n K) := by
  let x := (2+4*(C:ℝ))*D A a n y
  have pos : 0 ≤ x :=
    mul_nonneg (by positivity) (Dpos (by positivity)).le
  have u : (mass A n y C a:ℝ) ≤ x := Nat.floor_le pos
  have e := Nat.mul_div_le (mass A n y C a * factor c n K) (StageDescent.Series.h n)
  dsimp only [allowance]
  refine le_trans (b:=(mass A n y C a:ℝ) * factor c n K) (by exact_mod_cast e) ?_
  exact (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans_eq (by unfold x;ring)

end AtgCheck.Islands
