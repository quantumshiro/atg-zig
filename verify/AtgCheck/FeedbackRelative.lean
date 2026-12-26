import AtgCheck.FeedbackSpare

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

def rel (A : ℕ) (u : ℝ) (n : ℕ) := (e A n:ℝ)*hp u n

variable {A n : ℕ} {u v : ℝ} {f : ℕ → ℝ}

lemma rpos : 0 < rel A u n := mul_pos (Nat.cast_pos.mpr epos) hp_pos

lemma add (A n : ℕ) (u v : ℝ) : rel A u n * hp v n = rel A (u+v) n := by
  rw [rel,rel,hp_add,mul_assoc]

lemma zero (A n : ℕ) : rel A 0 n = e A n := by unfold rel hp; rw [power.zero,mul_one]

lemma mono (h : u ≤ v) : rel A u n ≤ rel A v n :=
  mul_le_mul_of_nonneg_left (power.mono h) (Nat.cast_nonneg _)

theorem relative (A : ℕ) (h : u < v) : Spare (rel A u) (rel A v) :=
  (Spare.power (J:=N) h).mul (fun _ => Nat.cast_nonneg _)

theorem pay (A : ℕ) (h : u < v) (hf : Slow N f) :
    Spare (fun n => f n * rel A u n) (rel A v) := by
  apply ((Spare.overhead hf h).mul (fun n => Nat.cast_nonneg (α:=ℝ) (e A n))).lhs
  exact Eventually.of_forall fun n => (mul_left_comm ..).le

theorem scaling (A z : ℕ) : ∀ᶠ n in atTop, (e (A+z) n:ℝ) = rel A (-(z:ℝ)) n := by
  filter_upwards [before (A+z)] with n h0
  rw [Nat.mul_add] at h0
  have eq : e (A+z) n * H z n = e A n := by
    rw [e,e,mul_assoc,Series.P,Series.P,H,←pow_add,Nat.mul_add]
    congr 2
    omega
  rw [rel,hp_neg,hp_nat,←div_eq_mul_inv,eq_div_iff (Nat.cast_pos.mpr Hpos).ne']
  exact_mod_cast eq

variable (b : Budget)

structure Values (b : Budget) (n : ℕ) : Prop where
  advice : (b.D n:ℝ) = rel b.A (b.c-(b.K:ℝ)) n
  auxiliary : (b.B n:ℝ) = rel b.A (10*b.c-(b.K:ℝ)) n
  steps : (b.m n:ℝ) = rel b.A (20*b.c-(b.K:ℝ)) n
  workers : (T n:ℝ)*b.L n = rel b.A (b.A-(b.c₀:ℝ)) n
  q : (b.Q n:ℝ)*U₀ n = hp b.K n
  u : (U₀ n:ℝ) ≤ hp 1 n

theorem values : ∀ᶠ n in atTop, b.Values n := by
  filter_upwards [scaling b.A (b.K-b.c), scaling b.A (b.K-10*b.c),
    scaling b.A (b.K-20*b.c),scaling b.c₀ (b.A-b.c₀)] with n d y m w
  have h₁ := b.bundle
  have h₂ := b.factor
  have h₃ := b.basic
  rw [Nat.cast_sub (by omega),neg_sub] at d
  rw [Nat.cast_sub (by omega),neg_sub,Nat.cast_mul,Nat.cast_ofNat] at y m
  rw [Nat.add_sub_of_le (by omega),Nat.cast_sub (by omega)] at w
  refine ⟨d,y,m,?_,?_,?_⟩
  · rw [rel,w,add,neg_add_cancel,zero]
    exact (Nat.cast_mul ..).symm
  · rw [hp_nat]
    exact_mod_cast b.intervals n
  rw [hp_real,Real.rpow_one]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self n 20)

end Budget
end AtgCheck.Feedback
