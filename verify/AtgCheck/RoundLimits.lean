import AtgCheck.RoundCompare

/-! Rational final loads, integer padding lengths and the executable
logarithmic schedule. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

theorem with_active (b x n s y : ℕ) :
    (x*power s-n)^100*power b ≤ y^100*power (s*100) ↔
    (x:ℝ) ≤ (n:ℝ)/power s + (y:ℝ)*(power b:ℝ)^(-0.01:ℝ) := by
  have hp : 0<(power s:ℝ) := by exact_mod_cast positive _
  have t := shrink_iff (b:=b) (x:=x*power s-n) (y:=y*power s) (j:=1)
    (by decide : 0<(100:ℕ))
  rw [Nat.mul_one,mul_pow,scaled] at t
  rw [← t]
  rw [show (-0.01:ℝ) = -((1:ℕ):ℝ)/100 by norm_num,neg_div]
  rw [← sub_le_iff_le_add']
  by_cases q : n ≤ x*power s
  · rw [Nat.cast_sub q]
    push_cast
    rw [mul_right_comm (y:ℝ) (power s:ℝ),← div_le_iff₀ hp,sub_div,mul_div_cancel_right₀ _ hp.ne']
  · have c : (x:ℝ)*power s ≤ n := by exact_mod_cast le_of_not_ge q
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge q),Nat.cast_zero]
    constructor
    · exact fun _ => le_trans (sub_nonpos.mpr ((le_div_iff₀ hp).mpr c)) (by positivity)
    · exact fun _ => by positivity

def minimum (c p L N : ℕ) := max (1000*max 256 (max (2*c) (192*p))) (span L*N)

theorem sufficient {p : ℕ} (width : b<power 192) (room : minimum c p L N ≤ b) :
    256 ≤ unit (power b) ∧ 2*c≤unit (power b) ∧
    (level (power b)+1)^p ≤ power (unit (power b)) ∧
    N ≤ rounds (power b) L := by
  obtain ⟨q,t⟩ := max_le_iff.mp room
  rw [unit,height]
  refine ⟨?_,?_,?_,?_⟩
  · omega
  · omega
  · have e := poly_bound (p:=p) width (by omega)
    rwa [height,unit,height] at e
  · rw [rounds,height,Nat.le_div_iff_mul_le (span_pos L),mul_comm]
    exact t

def ceilingLog (b j : ℕ) := (b*j+999)/1000

theorem upper_power (b j : ℕ) : scale (power b) j ≤ power (ceilingLog b j) := by
  apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ)≠0) (by positivity)
  have e := real_power b j 1000 (by decide)
  push_cast at e
  rw [scale,e,← Nat.cast_pow,scaled]
  exact Nat.cast_le.mpr (mono (by unfold ceilingLog; omega))

end AtgCheck.Halving.Scale
