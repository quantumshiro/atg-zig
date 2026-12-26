import AtgCheck.StageDescentReserve

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Rounding the common volume and paying the final polylogarithmic
overhead. All estimates are uniform in the entering stage size Y. -/

def D (A : ℕ) (a : ℝ) (n : ℕ) (Y : ℝ) := Y * hp (-a) n + e A n
def start (A : ℕ) (a κ : ℝ) (n : ℕ) (Y : ℝ) := ⌈D A a n Y * hp (2*κ) n⌉₊
def budget (A : ℕ) (a κ : ℝ) (n : ℕ) (Y : ℝ) := volume (start A a κ n Y)

variable {A n w b i : ℕ} {a κ Y : ℝ}

lemma lowerD (hy : 0 ≤ Y) : (e A n:ℝ) ≤ D A a n Y :=
  le_add_of_nonneg_left (mul_nonneg hy hp_pos.le)

lemma Dpos (hy : 0 ≤ Y) : 0 < D A a n Y :=
  (Nat.cast_pos.mpr epos).trans_le (lowerD hy)

lemma upperD (ha : 0 ≤ a) (hy : 0 ≤ Y) (cap : Y ≤ e A n * hp A n) :
    D A a n Y ≤ 2*e A n * hp A n := by
  have h : hp (-a) n ≤ 1 := (power.mono (neg_nonpos.mpr ha)).trans_eq power.zero
  have g : 1 ≤ hp (A:ℝ) n := hp_unit (by positivity)
  change Y * hp (-a) n + (e A n:ℝ) ≤ _
  nlinarith only [cap,mul_le_mul_of_nonneg_left h hy,mul_le_mul_of_nonneg_left g
    (Nat.cast_nonneg (α:=ℝ) (e A n))]

lemma start_low (hk : 0 ≤ κ) (hy : 0 ≤ Y) : e A n ≤ start A a κ n Y := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact (lowerD hy).trans ((le_mul_of_one_le_right (Dpos hy).le
    (hp_unit (show 0 ≤ 2*κ by positivity))).trans (Nat.le_ceil _))

lemma start_up (hk : 0 ≤ κ) (hy : 0 ≤ Y) :
    (start A a κ n Y:ℝ) ≤ 2 * (D A a n Y * hp (2*κ) n) := by
  have h : 1 ≤ D A a n Y * hp (2*κ) n :=
    one_le_mul_of_one_le_of_one_le
      ((by exact_mod_cast epos (A:=A) (n:=n) : (1:ℝ) ≤ e A n).trans (lowerD hy))
      (hp_unit (by positivity))
  unfold start
  have := Nat.ceil_lt_add_one (zero_le_one.trans h)
  linarith

lemma estimate (r : Ready A w b n) (hk : 0 ≤ κ) (hw : 13 ≤ κ*w)
    (hy : 0 ≤ Y) (hi : i ≤ r.schedule.J) :
    (budget A a κ n Y i:ℝ) ≤ 16384 * D A a n Y * hp (3*κ) n := by
  rw [budget, volume, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have u := (r.growth hk hw hi)
  have l := start_up (A:=A) (a:=a) (n:=n) hk hy
  refine (mul_le_mul u l (by positivity) (by have : 0 < hp κ n := hp_pos; positivity)).trans ?_
  rw [show 3*κ = κ + 2*κ by ring,hp_add]
  exact le_of_eq (by ring)

theorem polynomial (r : Ready A w b n) (ha : 0 ≤ a) (hk : 0 ≤ κ)
    (hw : 13 ≤ κ*w) (hy : 0 ≤ Y) (cap : Y ≤ e A n * hp A n) (hi : i ≤ r.schedule.J) :
    (budget A a κ n Y i:ℝ) ≤ 32768 * e A n * hp (A+3*κ) n := by
  refine (estimate r hk hw hy hi).trans ?_
  have := upperD ha hy cap
  rw [hp_add (a:=(A:ℝ))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this
    (by norm_num : (0:ℝ) ≤ 16384)) hp_pos.le).trans ?_
  exact le_of_eq (by ring)

/-- Merging, case verification, compaction and exact low-height
evaluation may all be included in overhead f. -/
theorem size {f : ℕ → ℝ} (h : Slow N f) (hk : 0 < κ) (hw : 13 ≤ κ*w) (A b : ℕ) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ (r : Ready A w b n) (Y : ℝ), 0 ≤ Y → ∀ i ≤ r.schedule.J,
      f n * budget A a κ n Y i ≤ D A a n Y * hp (4*κ) n := by
  filter_upwards [((Slow.const N 16384).mul h).bound hk] with n hn
  intro r Y hy i hi
  have z := estimate (a:=a) r hk.le hw hy hi
  have d0 := Dpos (A:=A) (a:=a) (n:=n) hy
  have q : f n ≤ hp κ n / 16384 := by change 16384*f n ≤ hp κ n at hn; linarith
  have p : 0 < hp κ n := hp_pos
  refine (mul_le_mul q z (by positivity) (by positivity)).trans ?_
  rw [show 4*κ = κ + 3*κ by ring,hp_add (a:=κ)]
  exact le_of_eq (by ring)

end Series
end AtgCheck.StageDescent
