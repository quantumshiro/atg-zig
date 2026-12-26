import AtgCheck.FeedbackRelative

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

open AtgCheck.Transfer.Growth
variable (b : Budget)

/-! The main graph is padded to an integral count of H-gate
bundles. Include the router with any fixed polylogarithmic overhead
per pin and no dependence on the selector. -/

def s (n : ℕ) := ⌈rel b.A (2*b.ε) n / H b.K n⌉₊
def S (n : ℕ) := H b.K n*b.s n

theorem padded (n : ℕ) :
    rel b.A (2*b.ε) n ≤ b.S n ∧ (b.S n:ℝ) ≤ rel b.A (2*b.ε) n + H b.K n := by
  have k : (0:ℝ) < H b.K n := Nat.cast_pos.mpr Hpos
  have l : (0:ℝ) < rel b.A (2*b.ε) n := rpos
  rw [S,s,Nat.cast_mul]
  constructor
  · exact (div_le_iff₀' k).mp (Nat.le_ceil _)
  have t := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_pos l k).le).le k.le
  rwa [mul_add,mul_div_cancel₀ _ k.ne',mul_one] at t

lemma base (n : ℕ) : (e b.A n:ℝ) ≤ b.S n := by
  apply le_trans _ (b.padded n).1
  rw [←zero b.A n]
  exact mono (by have := b.pos; positivity)

lemma Spos (n : ℕ) : 0 < b.S n := Nat.cast_pos.mp (rpos.trans_le (b.padded n).1)

lemma Hslow (K : ℕ) : Slow J (fun n => H K n) := by simpa only [←hp_nat] using hp_slow K

theorem main : ∀ᶠ n in atTop, (b.S n:ℝ) ≤ 2*rel b.A (2*b.ε) n := by
  filter_upwards [(Spare.slow (Hslow b.K) b.A).le] with n h
  rw [←zero b.A n] at h
  have l := h.trans (mono (show 0 ≤ 2*b.ε by have := b.pos; positivity))
  linarith only [l,(b.padded n).2]

theorem router {f : ℕ → ℝ} (hf : Slow N f) :
    ∀ᶠ n in atTop, rel b.A b.ε n + f n * e b.A n ≤ b.S n := by
  have l : b.ε < 2*b.ε := by linarith [b.pos]
  have t := (relative b.A l).add (pay b.A (by linarith [b.pos] : 0 < 2*b.ε) hf)
  filter_upwards [t.le] with n h
  rw [zero] at h
  exact h.trans (b.padded n).1

def controls (K d n : ℕ) := d * (n^4 * ((1+n/20)*(n*K)) + n*K)

theorem overhead (K d : ℕ) : Slow N (fun n => controls K d n) := by
  have p := Poly.scale N
  have k := p.mul (Poly.const N K)
  have m := ((Poly.power N 4).mul (((Poly.const N 1).add p).mul k)).add k
  apply (Slow.poly ((Poly.const N d).mul m)).le
  filter_upwards with n
  refine ⟨Nat.cast_nonneg _,?_⟩
  change (controls K d n:ℝ) ≤ d*((n:ℝ)^4*((1+n)*(n*K))+n*K)
  unfold controls
  push_cast
  gcongr
  exact Nat.div_le_self _ _

lemma realPower (n : ℕ) (x : ℝ) : (V n:ℝ)^x = power J x n := by
  rw [V,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm]
  rfl

theorem sizes : ∀ᶠ n in atTop, (V n:ℝ)^(0.9:ℝ) ≤ b.s n ∧ (b.S n:ℝ) ≤ (V n:ℝ)^(1.2:ℝ) := by
  have x := Spare.smaller (Hslow b.K) b.A (by norm_num : (0.9:ℝ) < 1)
  have y := Spare.overhead (((Slow.const J 2).mul Tslow).mul (hp_slow (2*b.ε)))
    (by norm_num : (1:ℝ) < 1.2)
  filter_upwards [x.le,y.le,b.main] with n h₁ h₂ h₃
  rw [realPower,realPower]
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < H b.K n from Nat.cast_pos.mpr Hpos)
    have t := h₁.trans (b.base n)
    rwa [S,Nat.cast_mul] at t
  apply h₃.trans
  rw [←Vreal] at h₂
  have e' : (e b.A n:ℝ) ≤ T n*(V n:ℝ) := by exact_mod_cast e_upper b.A n
  unfold rel
  nlinarith only [h₂,mul_le_mul_of_nonneg_right e' (hp_pos (a:=2*b.ε) (n:=n)).le]

end Budget
end AtgCheck.Feedback
