import AtgCheck.IslandPoly

/-! The physical size of the tag stage, including padded calls,
the widening from g to ceil(g^(1+κ)) and the input pins. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open StageDescent.Series
variable {r c n A y B C K : ℕ} {κ a : ℝ}

def supply (A n y C c K : ℕ) (a : ℝ) :=
  allowance (h n) c n K (mass A n y C a)
def word (A n : ℕ) (κ : ℝ) := StageDescent.Series.width κ (first A n)

lemma fill (early : (A+10)*n ≤ h n) (small : r ≤ T n) :
    ((2*B*supply A n y C c K a+r*2^first A n:ℕ):ℝ) * h n ≤
      (2*B*((2+4*(C:ℝ))*factor c n K)+1) * D A a n y := by
  have z : ((r*2^first A n:ℕ):ℝ)*h n ≤ D A a n y := by
    refine le_trans (b:=(e A n:ℝ)) ?_ (lowerD (by positivity))
    exact_mod_cast space early small
  have l := measured A n y C c K a
  have m := mul_le_mul_of_nonneg_left l (by positivity : 0≤2*(B:ℝ))
  rw [Nat.cast_add]
  unfold supply
  push_cast at m ⊢
  push_cast at z
  linarith only [z,m]

lemma reserve (early : (A+10)*n ≤ h n) (small : r ≤ T n) (hk : 0≤κ) :
    (r:ℝ) ≤ D A a n y * hp κ n := by
  have t : r ≤ r*2^first A n*h n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<2^first A n)).trans
      (Nat.le_mul_of_pos_right _ hpos)
  have h := (Nat.cast_le (α:=ℝ)).mpr (t.trans (space early small))
  have z := h.trans (lowerD (a:=a) (Y:=(y:ℝ)) (by positivity))
  exact z.trans (le_mul_of_one_le_right (Dpos (by positivity)).le (hp_unit hk))

theorem area (early : (A+10)*n ≤ h n) (small : r ≤ T n) (hk : 0≤κ) :
    (hardware c (first A n) (word A n κ) r (supply A n y C c K a) B (n+c):ℝ) ≤
      D A a n y * hp κ n * coefficient B c C n K := by
  let total := 2*B*supply A n y C c K a+r*2^first A n
  let Q := 2*B*((2+4*(C:ℝ))*factor c n K)+1
  have s : (total:ℝ)*h n ≤ Q*D A a n y := fill early small
  have w : (word A n κ:ℝ) ≤ 2*h n*hp κ n := tag_width hk (Nat.sub_le ..)
  have m : (total:ℝ)*word A n κ ≤ 2*(Q*D A a n y)*hp κ n := by
    calc
      _ ≤ total*(2*(h n:ℝ)*hp κ n) := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)
      _ = 2*((total:ℝ)*h n)*hp κ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by norm_num)) hp_pos.le
  have z := reserve (y:=y) (a:=a) early small hk
  have v := mul_le_mul_of_nonneg_right m
    (show 0 ≤ 5000*(c:ℝ)^9*(1+((n:ℝ)+c)) by positivity)
  unfold hardware coefficient
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul 5000]
  change _ + ↑(5000:ℕ)*(total:ℝ)*_ * _ * _ ≤ _
  push_cast
  unfold Q at v
  linarith only [z,v]

end AtgCheck.Islands
