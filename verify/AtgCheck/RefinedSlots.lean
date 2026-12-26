import AtgCheck.Refresh

/-! Any power-of-two multiple of the original subdivision retains the
same fraction of each mass. The variance is charged at the final scale. -/
noncomputable section
namespace AtgCheck.Shrink
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {z : ℕ}

def subarcs (z : ℕ) (i : Fin 4) := z*ports i

theorem refined_degree (s d t : ℕ) :
    d*(3*t)*(∑ i, subarcs s i) + s*(d*t) = (256*s)*(4*t)*d := by
  simp only [subarcs,← mul_sum]
  linear_combination s * regular d t

def parts (z : ℕ) (x : Fin 4 → ℕ) (i : Fin 4) :=
  ∑ j, (split (x i) (subarcs z i) j)^2

theorem retained (hz : 0<z) (x : Fin 4 → ℕ) (i : Fin 4) :
    256*z*parts z x i ≤ (1024/1023)*((x i:ℝ)^2/mass i)+256*z*subarcs z i/4 := by
  obtain ⟨hn,hq,e,_⟩ := floor i
  have hp : (0:ℝ)<subarcs z i := by unfold subarcs;push_cast;positivity
  have v := variance (even (x i) _ (by exact_mod_cast hp : 0<subarcs z i))
  unfold parts
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm _ ((1024:ℝ)/1023)]
  have q : (subarcs z i:ℝ)*((x i:ℝ)^2/mass i) = z*(256*(1023/1024)*(x i)^2) := by
    rw [subarcs,Nat.cast_mul,e]
    field_simp
  rw [q]
  linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg z (α:=ℝ))]

theorem many (hz : 0<z) (x : I → Fin 4 → ℕ) :
    256*z*(∑ i, ∑ j, parts z (x i) j) ≤
      1024/1023*(∑ i, cost (x i)) + 256*z*(Fintype.card I*(341*z))/4 := by
  have total : ∑ i, (subarcs z i:ℝ) = 341*z := by
    simp [Fin.sum_univ_succ,subarcs,ports]
    ring
  have h (i) := sum_le_sum (s:=univ) fun j _ => retained hz (x i) j
  simp only [sum_add_distrib,← sum_div,← mul_sum,total] at h
  have b := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at b
  unfold cost
  linarith

theorem refined (hz : 0<z) {x y : I → Fin 4 → ℕ} {v f : I → ℝ}
    {h old j m c : ℝ} (hh : 0 ≤ h) (hj : 0 ≤ j)
    (number : (Fintype.card I:ℝ)*341 ≤ 256*h)
    (demand_le : (∑ i, v i) ≤ old + 3*Fintype.card I/4)
    (eq2 : ∀ i, cost (x i) + cost (y i) ≤ j*v i+c*(m^2+(f i)^2)) :
    256*z*h*(∑ i, ∑ k, parts z (cheaper x y i) k) ≤
      rho j*(h*old) + (rho j*(3*h*Fintype.card I/4) +
        512/1023*h*c*(Fintype.card I*m^2 + ∑ i, (f i)^2) + (256*z*h)^2/4) := by
  have bound := sum_le_sum (s:=univ) (fun i _ => eq2 i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at bound
  have e := half x y
  rw [sum_add_distrib] at e
  have kept := e.trans bound
  have paid := many hz (cheaper x y)
  have q := mul_le_mul_of_nonneg_left number (sq_nonneg (z:ℝ))
  have t := mul_le_mul_of_nonneg_left demand_le hj
  unfold rho
  have aux := mul_le_mul_of_nonneg_left kept hh
  linarith [mul_le_mul_of_nonneg_left q hh,mul_le_mul_of_nonneg_left t hh,
    mul_le_mul_of_nonneg_left paid hh]

end AtgCheck.Shrink
