import AtgCheck.FeedbackBudget

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

variable (b : Budget)

theorem pin_exact (K A r : ℕ) :
    ∀ᶠ n in atTop, H K n ∣ pin A r n ∧ pin A r n * 2^r = P A n := by
  filter_upwards [before (A+K+1),eventually_ge_atTop r] with n hv hr
  simp only [Nat.mul_add,Nat.mul_one] at hv
  refine ⟨Nat.pow_dvd_pow 2 (by omega : n*K ≤ h n - n*A - r),?_⟩
  rw [pin,←pow_add,Nat.sub_add_cancel (by omega)]
  rfl

theorem intervals (n : ℕ) : b.Q n * U₀ n = H b.K n := by
  have l := (Nat.div_le_self n 20).trans (Nat.le_mul_of_pos_right n b.Kpos)
  rw [Q,unit,U₀,H,←pow_add,Nat.sub_add_cancel l]

lemma qp (n : ℕ) : b.Q n ∣ H b.K n := ⟨U₀ n,(b.intervals n).symm⟩

structure Aligned (b : Budget) (n : ℕ) : Prop where
  p : H b.K n ∣ b.p n
  pw : H b.K n ∣ b.pw n
  broadcast : H b.K n ∣ T n
  advice : H b.K n ∣ P (b.A+(b.K-b.c)) n
  auxiliary : H b.K n ∣ P (b.A+(b.K-10*b.c)) n
  steps : H b.K n ∣ P (b.A+(b.K-20*b.c)) n
  rails : 64*b.E n ≤ e b.A n
  lower : e b.A n ≤ 128*b.E n
  capacity : b.limit n*2^b.r = e b.A n
  sparse : 100*b.limit n < b.E n
  pins : 8*(2*b.k*b.p n+b.pw n) < P b.A n

theorem eventual : ∀ᶠ n in atTop, b.Aligned n := by
  filter_upwards [pin_exact b.K b.A (radius b.k),pin_exact b.K b.A b.r,
    divisibility b.K,pin_exact b.K (b.A+(b.K-b.c)) 0,pin_exact b.K (b.A+(b.K-10*b.c)) 0,
    pin_exact b.K (b.A+(b.K-20*b.c)) 0] with n hp hv ht hd hb hm
  have pair' : b.p n * 2^radius b.k = P b.A n := hp.2
  have few : 64*(b.k*b.p n) ≤ P b.A n ∧ P b.A n ≤ 128*(b.k*b.p n) := by
    rw [←pair']
    obtain ⟨l,u⟩ := pair b.dimension
    constructor <;> nlinarith only [Nat.mul_le_mul_left (b.p n) l,Nat.mul_le_mul_left (b.p n) u]
  have top : 64*b.E n ≤ e b.A n := by
    rw [E,←mul_assoc,e,mul_comm (T n)]
    exact Nat.mul_le_mul_right _ few.1
  have low : e b.A n ≤ 128*b.E n := by
    rw [E,←mul_assoc,e,mul_comm (T n)]
    exact Nat.mul_le_mul_right _ few.2
  have eq : b.limit n*2^b.r = e b.A n := by rw [limit,mul_assoc,hv.2]; rfl
  have small := Nat.mul_lt_mul_of_pos_left b.small (b.lpos n)
  rw [eq] at small
  have spe := Nat.mul_lt_mul_of_pos_left b.small (pinpos b.A b.r n)
  rw [hv.2] at spe
  refine ⟨hp.1,dvd_mul_of_dvd_right hv.1 _,ht,by simpa [pin,Series.P] using hd.1,
    by simpa [pin,Series.P] using hb.1,by simpa [pin,Series.P] using hm.1,
    top,low,eq,by omega,?_⟩
  rw [pw, mul_assoc 2]
  omega

namespace Aligned
variable {b : Budget} {n : ℕ} (g : b.Aligned n)
include g

theorem valid : Rails b.A n (b.E n) := ⟨b.Epos n,by have := g.rails; omega,g.lower⟩

theorem gap {Δ δ : ℝ} (d : 0 < δ) (width : 512*Δ < δ*2^b.r) :
    Δ*b.limit n < δ/4*b.E n := by
  have eq : (b.limit n:ℝ)*2^b.r = (e b.A n:ℝ) := by exact_mod_cast g.capacity
  have low : (e b.A n:ℝ) ≤ 128*b.E n := by exact_mod_cast g.lower
  have k := mul_lt_mul_of_pos_right width (Nat.cast_pos.mpr (b.lpos n))
  rw [mul_assoc δ,mul_comm ((2:ℝ)^b.r),eq] at k
  linarith only [k,mul_le_mul_of_nonneg_left low d.le]

end Aligned
end Budget
end AtgCheck.Feedback
