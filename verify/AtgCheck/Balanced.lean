import AtgCheck.Mass

/-! Integer subdivision and the demand side of (10.3). -/
noncomputable section
namespace AtgCheck.Shrink
open Finset
open scoped Classical
variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def balanced {n : ℕ} (w : Fin n → ℝ) (b : ℝ) :=
  (∑ i, w i) = b ∧ ∃ c : ℝ, ∀ i, c ≤ w i ∧ w i ≤ c+1

def split (b n : ℕ) (i : Fin n) : ℝ := (b/n:ℕ) + if i.val < b%n then (1:ℝ) else 0

theorem even (b n : ℕ) (hn : 0<n) : balanced (split b n) b := by
  have small := Nat.mod_lt b hn
  constructor
  · unfold split
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← sum_filter]
    have e : (univ.filter (fun i : Fin n => i.val < b%n)) = Finset.Iio (⟨b%n,small⟩ : Fin n) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
    rw [e,sum_const,nsmul_eq_mul,mul_one,Fin.card_Iio]
    exact_mod_cast (show n*(b/n)+b%n = b by rw [add_comm,Nat.mod_add_div])
  refine ⟨(b/n:ℕ),fun i => ?_⟩
  unfold split
  split <;> constructor <;> linarith

theorem variance {n : ℕ} {w : Fin n → ℝ} {b : ℝ} (h : balanced w b) :
    (n:ℝ)*(∑ i, (w i)^2) ≤ b^2+n^2/4 := by
  obtain ⟨sum,c,hc⟩ := h
  have each (i) : (w i)^2 ≤ (2*c+1)*w i - c*(c+1) := by
    have e := hc i
    nlinarith [mul_nonneg (sub_nonneg.mpr e.1) (sub_nonneg.mpr e.2)]
  have le := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_sub_distrib,← mul_sum,sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  linear_combination (n:ℝ) * le + sq_nonneg (b - n*(c+1/2))

theorem concatenate {t : ℕ} (ht : 0<t) (x : Fin t → ℝ)
    {w : Fin (3*t) → ℝ} (h : balanced w (∑ i, x i)) :
    3*(∑ i, (w i)^2) ≤ (∑ i, (x i)^2)+3*(3*t:ℝ)/4 := by
  have c := variance h
  push_cast at c
  have s : (∑ i, x i)^2 ≤ (t:ℝ)*(∑ i, (x i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by positivity)
  linarith

def demand {t : ℕ} (w v : I → Fin (3*t) → ℝ) : ℝ :=
  ∑ i, ∑ j, (3*(w i j)^2+(v i j)^2)

def old {t : ℕ} (x : I → Fin t → ℝ) (v : I → Fin (3*t) → ℝ) : ℝ :=
  ∑ i, ((∑ j, (x i j)^2) + ∑ j, (v i j)^2)

theorem groups {t : ℕ} (ht : 0<t) (x : I → Fin t → ℝ) (v w : I → Fin (3*t) → ℝ)
    (h : ∀ i, balanced (w i) (∑ j, x i j)) :
    demand w v ≤ old x v + 3*((Fintype.card I:ℝ)*(3*t))/4 := by
  have m := sum_le_sum (s:=univ) (fun i _ => add_le_add_left (concatenate ht (x i) (h i))
    (∑ j, (v i j)^2))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at m
  simp only [demand,old,sum_add_distrib,← mul_sum]
  linarith

end AtgCheck.Shrink
