import AtgCheck.Balanced
import Mathlib.Tactic.FinCases

/-! A single power-of-two growth factor permits the same relative
loss at every supply type, in both placements. -/
noncomputable section
namespace AtgCheck.Shrink
open Finset
open scoped Classical
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def mass : Fin 4 → ℝ := ![8/31,4/31,40/93,16/31]
def ports : Fin 4 → ℕ := ![66,33,110,132]

theorem floor (i : Fin 4) :
    (0:ℝ)<ports i ∧ 0<mass i ∧ (ports i:ℝ) = 256 * mass i * (1023/1024) ∧
    (ports i:ℝ) ≤ 256*mass i ∧ 256*mass i < ports i + 1 := by
  fin_cases i <;> norm_num [ports,mass]

theorem regular (d t : ℕ) :
    d*(3*t)*(∑ i, ports i) + d*t = 256*(4*t)*d := by
  norm_num [Fin.sum_univ_succ,ports]
  ring

def piece (b : ℕ) (i : Fin 4) : ℝ := ∑ j, (split b (ports i) j)^2

theorem one (i : Fin 4) (b : ℕ) :
    256*piece b i ≤ (1024/1023)*((b:ℝ)^2/mass i)+256*ports i/4 := by
  obtain ⟨hn,hq,e,_⟩ := floor i
  have h := variance (even b _ (by exact_mod_cast hn : 0<ports i))
  unfold piece
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_left_comm _ ((1024:ℝ)/1023)]
  have q : (ports i:ℝ)*((b:ℝ)^2/mass i) = 256*(1023/1024)*b^2 := by
    rw [e]
    field_simp
  rw [q]
  linarith

def cost (x : Fin 4 → ℕ) : ℝ := ∑ i, (x i:ℝ)^2/mass i
def squares (x : Fin 4 → ℕ) : ℝ := ∑ i, piece (x i) i

theorem parallel (x : I → Fin 4 → ℕ) :
    256*(∑ i, squares (x i)) ≤
      1024/1023*(∑ i, cost (x i)) + 256*(Fintype.card I*341)/4 := by
  have total : ∑ i, (ports i:ℝ) = 341 := by norm_num [ports,Fin.sum_univ_succ]
  have h (i : I) := sum_le_sum (s:=univ) (fun j _ => one j (x i j))
  simp only [sum_add_distrib,← sum_div,← mul_sum,total] at h
  have r := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at r
  unfold squares cost
  linarith

def cheaper (x y : I → Fin 4 → ℕ) :=
  if (∑ i, cost (x i)) ≤ (∑ i, cost (y i)) then x else y

theorem half (x y : I → Fin 4 → ℕ) :
    2*(∑ i, cost (cheaper x y i)) ≤ ∑ i, (cost (x i) + cost (y i)) := by
  rw [sum_add_distrib]
  unfold cheaper
  split <;> linarith

end AtgCheck.Shrink
