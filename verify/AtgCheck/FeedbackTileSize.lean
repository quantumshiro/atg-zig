import AtgCheck.FeedbackCompressor

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! Quantitative cost of verifying a padded side trace. The number
of rows is rounded up to a power of two once. Multiplying the
per-tile cap by the number of tiles restores the row count. -/

def tileBits (n : ℕ) := 2*h n/5
def tile (n : ℕ) := 2^tileBits n

lemma tile_bounds (n : ℕ) : (tile n:ℝ) ≤ power J 0.4 n ∧ power J 0.4 n ≤ 2*tile n := by
  have l : (tileBits n:ℝ)*5 ≤ 2*h n := by exact_mod_cast Nat.div_mul_le_self (2*h n) 5
  have u : 2*(h n:ℝ) < 5*(tileBits n+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (2*h n) (by decide : 0 < 5)
  change _ ≤ (2:ℝ)^((0.4:ℝ)*h n) ∧ (2:ℝ)^((0.4:ℝ)*h n) ≤ _
  rw [tile,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,mul_comm 2,
    ←Real.rpow_add_one (by norm_num)]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num) <;> linarith only [l,u]

lemma tile_div (n : ℕ) : tile n ∣ V n := Nat.pow_dvd_pow _
  (show 2*h n/5 ≤ h n by omega)

variable (b : Budget)

def rowBits (n : ℕ) := Nat.clog 2 (b.m n * H b.c n)
def rows (n : ℕ) := 2^b.rowBits n

lemma trace (n : ℕ) : b.m n * H b.c n ≤ b.rows n ∧ b.rows n ≤ 2*(b.m n * H b.c n) := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases e' : 1 < b.m n * H b.c n
  · have a : 0 < b.rowBits n := Nat.clog_pos (by decide) e'
    have x : 2^(b.rowBits n-1) < b.m n * H b.c n := Nat.pow_pred_clog_lt_self (by decide) e'
    exact (show b.rows n = 2*2^(b.rowBits n-1) by
      rw [←pow_succ',Nat.sub_add_cancel a];rfl).le.trans (Nat.mul_le_mul_left _ x.le)
  have p : 0 < b.m n*H b.c n := Nat.mul_pos epos Hpos
  rw [rows,rowBits,show b.m n * H b.c n = 1 by omega]
  norm_num

theorem rows_small : Spare (fun n => b.rows n) (fun n => e b.A n) := by
  apply (b.side.const (by norm_num : (0:ℝ)<2)).lhs
  filter_upwards with n
  rw [hp_nat]
  exact_mod_cast (b.trace n).2

theorem work : ∀ᶠ n in atTop, (tile n:ℝ)*hp b.c n ≤ power J 0.5 n ∧
    (H b.K n:ℝ)*hp b.c n ≤ power J 0.5 n := by
  filter_upwards [(hp_slow b.c).bound (by norm_num : (0:ℝ)<0.1),
    ((Hslow b.K).mul (hp_slow b.c)).bound (by norm_num : (0:ℝ)<0.5)] with n h k
  exact ⟨(mul_le_mul (tile_bounds n).1 h hp_pos.le power.pos.le).trans_eq
    (by rw [←power.add]; norm_num),k⟩

theorem tiles : ∀ᶠ n in atTop, tile n ∣ b.rows n ∧
    ((b.rows n/tile n:ℕ):ℝ) ≤ power J 0.7 n := by
  filter_upwards [e_lower (b.A+(b.K-20*b.c)),
    (b.rows_small.const (by norm_num : (0:ℝ)<2)).le,
    Tslow.bound (by norm_num : (0:ℝ)<0.1)] with n m' r t
  have v : V n ≤ b.rows n := m'.trans
    ((Nat.le_mul_of_pos_right _ Hpos).trans (b.trace n).1)
  have p : tile n ∣ b.rows n := (tile_div n).trans
    (Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v))
  refine ⟨p,?_⟩
  apply le_of_mul_le_mul_right _ (power.pos (J:=J) (a:=0.4) (i:=n))
  have k := mul_le_mul_of_nonneg_left (tile_bounds n).2
    (Nat.cast_nonneg (α:=ℝ) (b.rows n/tile n))
  have eq : ((b.rows n/tile n:ℕ):ℝ)*tile n = b.rows n := by exact_mod_cast Nat.div_mul_cancel p
  have l : (e b.A n:ℝ) ≤ power J 0.1 n * power J 1 n :=
    (show (e b.A n:ℝ) ≤ T n * (V n:ℝ) by exact_mod_cast e_upper b.A n).trans
      (by rw [Vreal]; exact mul_le_mul_of_nonneg_right t power.pos.le)
  rw [mul_left_comm,eq] at k
  rw [←power.add,show (0.7:ℝ)+0.4 = 0.1+1 by norm_num,power.add]
  exact k.trans (r.trans l)

end Budget
end AtgCheck.Feedback
