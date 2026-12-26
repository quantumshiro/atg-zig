import AtgCheck.FeedbackTiled

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series

/-! Public constants and exact integral capacities for Section 15.
A and K are chosen last. The binary exponent r sets the fraction
reserved for the doubled message array. -/

structure Budget where
  k : ℕ
  r : ℕ
  K : ℕ
  A : ℕ
  c₀ : ℕ
  c : ℕ
  a : ℝ
  ε : ℝ
  C : ℝ
  dimension : 0 < k
  basic : c₀ < c
  bundle : 100*c < K
  factor : 10*c < A
  pos : 0 < ε
  spare : 10*ε < a
  tail : 2*ε < 0.01
  size : 1 ≤ C
  small : 12800 < 2^r

namespace Budget

def radius (k : ℕ) := Nat.clog 2 (64*k)
def pin (A r n : ℕ) := 2^(h n - n*A - r)
def U₀ (n : ℕ) := 2^(n/20)
def unit (K n : ℕ) := 2^(n*K-n/20)

lemma pair {k : ℕ} (p : 0 < k) : 64*k ≤ 2^radius k ∧ 2^radius k ≤ 128*k := by
  have u : 1 < 64*k := by omega
  have v : 0 < radius k := Nat.clog_pos (by decide) u
  have w : 2^(radius k-1) < 64*k := Nat.pow_pred_clog_lt_self (by decide) u
  exact ⟨Nat.le_pow_clog (by decide) _,by
    rw [show 2^radius k = 2^(radius k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel v]]
    omega⟩

lemma choose {δ : ℝ} (Δ : ℝ) (d : 0 < δ) :
    ∃ r : ℕ, 12800 < 2^r ∧ 512*Δ < δ*2^r := by
  have large := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨r,hr,hr'⟩ := ((large.eventually (eventually_gt_atTop 12800)).and
    (large.eventually (eventually_gt_atTop (512*Δ/δ)))).exists
  exact ⟨r,by exact_mod_cast hr,by rw [mul_comm δ]; exact (div_lt_iff₀ d).mp hr'⟩

variable (b : Budget)

def p (n : ℕ) := pin b.A (radius b.k) n
def E (n : ℕ) := b.k*b.p n*T n
def limit (n : ℕ) := T n*pin b.A b.r n
def pw (n : ℕ) := 16*pin b.A b.r n
def Q (n : ℕ) := unit b.K n
def D (n : ℕ) := e (b.A+(b.K-b.c)) n
def B (n : ℕ) := e (b.A+(b.K-10*b.c)) n
def m (n : ℕ) := e (b.A+(b.K-20*b.c)) n
def L (n : ℕ) := P b.c₀ n

lemma cpos : 0 < b.c := Nat.zero_lt_of_lt b.basic
lemma Kpos : 0 < b.K := Nat.zero_lt_of_lt b.bundle
lemma pinpos (A r n : ℕ) : 0 < pin A r n := by unfold pin; positivity
lemma ppos (n : ℕ) : 0 < b.p n := pinpos ..
lemma Epos (n : ℕ) : 0 < b.E n := Nat.mul_pos (Nat.mul_pos b.dimension (b.ppos n)) Tpos
lemma lpos (n : ℕ) : 0 < b.limit n := Nat.mul_pos Tpos (pinpos ..)
lemma qpos (n : ℕ) : 0 < b.Q n := Nat.two_pow_pos _

def controller (n : ℕ) : Size := ⟨b.E n,b.m n,b.limit n,b.Q n,b.Epos n,b.qpos n⟩

end Budget
end AtgCheck.Feedback
