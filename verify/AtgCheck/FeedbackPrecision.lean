import AtgCheck.FeedbackPins

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! The final denominator depends on the common exponent u, not on
the number of selectors. Its coordinate-barrier loss is logarithmic
in h even after a shift of 100E. -/

variable (b : Budget)

def grid (u n : ℕ) := e b.A n * H u n + 100*b.E n

theorem logarithmic (u : ℕ) : ∀ᶠ n in atTop,
    Poles.overhead (b.grid u n) (b.E n) ≤ 9+(n:ℝ)*u := by
  filter_upwards [b.eventual] with n g
  have e' : 0 < (b.E n:ℝ) := Nat.cast_pos.mpr (b.Epos n)
  have one : 1 ≤ (H u n:ℝ) := by exact_mod_cast Hpos (K:=u) (n:=n)
  have low : (e b.A n:ℝ) ≤ 128*b.E n := by exact_mod_cast g.lower
  have q : 1 + (b.grid u n:ℝ)/b.E n ≤ (2:ℝ)^((8:ℝ)+n*(u:ℝ)) := by
    rw [Real.rpow_add (by norm_num),Real.rpow_ofNat,
      show (2:ℝ)^(n*(u:ℝ)) = H u n by rw [←Nat.cast_mul,Real.rpow_natCast,H]; push_cast; rfl,
      ←le_sub_iff_add_le',div_le_iff₀ e',grid]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right low (zero_le_one.trans one),
      mul_le_mul_of_nonneg_left one e'.le,e']
  have l := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr q
  rw [Poles.overhead]
  linarith only [l]

theorem size_log (u : ℕ) : ∀ᶠ n in atTop,
    Real.logb 2 ((b.grid u n:ℝ)+1) ≤ 2*h n := by
  filter_upwards [upper ((Hslow u).add (Slow.const J 101)) b.A,b.eventual] with n z g
  have k : (b.E n:ℝ) ≤ e b.A n := by exact_mod_cast g.valid.upper
  have p : 1 ≤ (e b.A n:ℝ) := by exact_mod_cast epos (A:=b.A) (n:=n)
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),mul_comm 2,Real.rpow_mul
    (by norm_num),Real.rpow_ofNat,Real.rpow_natCast,grid]
  rw [V,Nat.cast_pow,Nat.cast_ofNat] at z
  push_cast
  linarith only [z,k,p]

theorem loss (u : ℕ) :
    Spare (fun n => Poles.overhead (b.grid u n) (b.E n)) (fun n => b.E n) ∧
    Spare (fun n => Real.logb 2 ((b.grid u n:ℝ)+1)) (fun n => b.E n) := by
  have k : Slow J (fun n => (n:ℝ)) := hslow.le (Eventually.of_forall fun n =>
    ⟨Nat.cast_nonneg _,by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le⟩)
  exact ⟨(b.valuesE (Spare.slow ((Slow.const J 9).add (k.mul (Slow.const J u))) b.A)).lhs
    (b.logarithmic u),(b.valuesE (Spare.slow ((Slow.const J 2).mul hslow) b.A)).lhs
    (b.size_log u)⟩

end Budget
end AtgCheck.Feedback
