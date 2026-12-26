import AtgCheck.HalfMeans
import AtgCheck.RepackBound

/-! A power-of-two envelope for the constants in (10.7). -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
namespace Binary

def structural (i t : ℕ) := 18+4*i+t
def padded (d : ℕ) := 3*(1+8*d^2)

lemma roots {u v : ℝ} (hu : 1≤u) (hv : 1≤v) :
    Real.sqrt (v*(8+64*u)) ≤ 9*u*v := by
  have e : 8+64*u ≤ (9*u)^2 := by nlinarith
  rw [Real.sqrt_le_iff,mul_pow (9*u)]
  refine ⟨by positivity,?_⟩
  rw [mul_comm v]
  exact mul_le_mul e (by nlinarith) (by linarith) (sq_nonneg _)

theorem envelope {K d : ℕ} (hk : 1≤(K:ℝ)) (hd : 1≤(d:ℝ)) :
    barConstant K d ≤ 256*(K:ℝ)^2*d := by
  let u : ℝ := K
  let v : ℝ := d
  have e : 1≤u*v := one_le_mul_of_one_le_of_one_le hk hd
  have h : u≤u*v := le_mul_of_one_le_right (by unfold u; positivity) hd
  have g : Real.sqrt (8+64*u) ≤ 9*u := by
    simpa only [one_mul,mul_one] using roots (u:=u) (v:=(1:ℝ)) hk le_rfl
  have z : 4+Real.sqrt (8+64*u)+Real.sqrt (v*(8+64*u)) ≤ 22*u*v := by
    linarith only [e,h,g,roots (u:=u) (v:=v) hk hd]
  have t := mul_le_mul_of_nonneg_left z (show 0≤6*(K:ℝ) by positivity)
  have f := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) K)
  unfold barConstant
  dsimp [u,v] at t f
  linarith only [hk,t,f]

theorem structure_bound (i t : ℕ) {d e : ℕ} (hd : (d:ℝ) ≤ power i)
    (he : (e:ℝ) ≤ power t) (e₁ : 1 ≤ (e:ℝ)) :
    barConstant (padded d) e ≤ power (structural i t) := by
  have u : (padded d:ℝ) = 3*(1+8*(d:ℝ)^2) := by simp [padded]
  have k : 1≤(padded d:ℝ) := by nlinarith [sq_nonneg (d:ℝ)]
  have b : (padded d:ℝ) ≤ 32*power i^2 := by
    linarith only [u,one_le_pow₀ (one i) (n:=2),
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2]
  refine (envelope k e₁).trans ?_
  calc
    _ ≤ 256*(32*power i^2)^2*power t := by gcongr
    _ = _ := by rw [structural,power,power,power,pow_add,pow_add,Nat.mul_comm 4 i,pow_mul]; ring

end Binary
end AtgCheck.Halving
