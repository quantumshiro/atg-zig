import AtgCheck.IslandTotal

/-! The same tagged processor implements every group of programs.
Code, advice, input and steps all count against the combined cap. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Tag.Cost Column
variable {c g w r L B : ℕ} {p : Processor}

def hardware (c g w r L B k : ℕ) :=
  6*r + 5000*(2*B*L+r*2^g)*w*c^9*(1+k)

theorem device (ok : p.Suitable g w c) (charged : p.instructions ≤ B * limit L r)
    {k : ℕ} (levels : p.levels ≤ k) :
    ∃ d, Plan g (p.height g) d ∧ d.layers ≤ 4*c^8 ∧
      r * (p.device g w d.calls).total p ≤ hardware c g w r L B k := by
  obtain ⟨plan,layout,layers,cost⟩ := Processor.size ok
  refine ⟨plan,layout,layers,(Nat.mul_le_mul_left r cost).trans ?_⟩
  have total : r*p.space g ≤ 2*B*L+r*2^g := by
    rw [Processor.space,mul_add]
    apply Nat.add_le_add_right
    have s : r*limit L r ≤ 2*L := Nat.mul_div_le ..
    exact (Nat.mul_le_mul_left r charged).trans (by linarith only [Nat.mul_le_mul_left B s])
  unfold hardware
  rw [mul_add r 6,mul_comm r 6]
  apply Nat.add_le_add_left
  calc
    _ = 5000*(r*p.space g)*w*c^9*(1+p.levels) := by ring
    _ ≤ _ := by gcongr

theorem cpu_levels (ok : p.Suitable g w c) {n : ℕ} (h : g ≤ 2^n) :
    p.levels ≤ n+c := by
  rw [Processor.levels,Nat.clog_le_iff_le_pow (by decide : 1<2),add_comm,pow_add]
  exact ok.width.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le h)

open StageDescent.Series
def first (A n : ℕ) := h n - (A+10)*n

theorem padding {A n : ℕ} (early : (A+10)*n ≤ h n) :
    T n*2^first A n*(h n)^10 = e A n := by
  rw [first,h,←pow_mul,e,P,mul_assoc,←pow_add]
  congr 2
  unfold h at *
  rw [add_mul] at early ⊢
  rw [mul_comm n 10, mul_comm n A]
  omega

lemma space {A n : ℕ} (early : (A+10)*n ≤ h n) (small : r ≤ T n) :
    r*2^first A n*h n ≤ e A n := by
  rw [←padding early]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ small) (Nat.le_pow (by decide))

end AtgCheck.Islands
