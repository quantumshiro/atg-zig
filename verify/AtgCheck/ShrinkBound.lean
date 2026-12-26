import AtgCheck.Subdivide
import AtgCheck.MassSix

/-! Global choice of placement across all blocks in (10.3).
All sums count the selector widths and both kinds of corrections. -/
noncomputable section
namespace AtgCheck.Shrink
open Finset
open scoped Classical
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def rho (j : ℝ) := (512/1023) * j

theorem decrease {j : ℝ} (hj : 31/16 < j) (top : j < 1023/512) :
    0 < rho j ∧ rho j < 1 := by unfold rho; constructor <;> linarith

theorem uniform : rho (63/32) = 1008/1023 ∧ rho (63/32) < 1 := by norm_num [rho]

/-- The outer weight is H = nd. The output network has 256H slots.
The last term uses a quarter unit of variance per new slot. -/
def penalty (j c m h r z : ℝ) :=
  rho j*(3*h*r/4) + 512/1023*h*c*(r*m^2+z) + (256*h)^2/4

theorem stage {x y : I → Fin 4 → ℕ} {v f : I → ℝ} {h old j m c : ℝ}
    (hh : 0 ≤ h) (hj : 0 ≤ j)
    (number : (Fintype.card I:ℝ)*341 ≤ 256*h)
    (demand_le : (∑ i, v i) ≤ old + 3*Fintype.card I/4)
    (eq2 : ∀ i, cost (x i) + cost (y i) ≤ j*v i+c*(m^2+(f i)^2)) :
    256*h*(∑ i, squares (cheaper x y i)) ≤
      rho j*(h*old) + penalty j c m h (Fintype.card I) (∑ i, (f i)^2) := by
  have bound := sum_le_sum (s:=univ) (fun i _ => eq2 i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at bound
  have e := half x y
  rw [sum_add_distrib] at e
  have kept := e.trans bound
  have t := parallel (cheaper x y)
  unfold rho penalty
  unfold rho
  apply le_trans (b:=h*((512/1023)*(j*(old+3*Fintype.card I/4) +
    c*(Fintype.card I*m^2+∑ i, (f i)^2)) + 256*(256*h)/4))
  · rw [mul_comm 256 h,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh
    have hd := mul_le_mul_of_nonneg_left demand_le hj
    linear_combination t + (512/1023)*kept + (512/1023)*hd + 64*number
  exact le_of_eq (by ring)

theorem shrink {t : ℕ} (ht : 0<t) (z : I → Fin t → ℝ) (v w : I → Fin (3*t) → ℝ)
    (h : ∀ i, balanced (w i) (∑ k, z i k))
    {x y : I × Fin (3*t) → Fin 4 → ℕ} {f : I × Fin (3*t) → ℝ}
    {j c m : ℝ} (hj : 0≤j)
    (rows : ∀ i, cost (x i) + cost (y i) ≤
      j*(3*(w i.1 i.2)^2+(v i.1 i.2)^2) + c*(m^2+(f i)^2)) :
    let H : ℝ := Fintype.card I*(4*t)
    256*H*(∑ i, squares (cheaper x y i)) ≤ rho j*(H*old z v) +
      penalty j c m H (Fintype.card (I × Fin (3*t))) (∑ i, (f i)^2) := by
  intro H
  apply stage (v:=fun i => 3*(w i.1 i.2)^2+(v i.1 i.2)^2) (by unfold H;positivity)
    hj _ _ rows
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,H]
    nlinarith [(show 0≤(Fintype.card I:ℝ)*(t:ℝ) by positivity)]
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  exact groups ht z v w h

end AtgCheck.Shrink
