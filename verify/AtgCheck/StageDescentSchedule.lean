import AtgCheck.StageDescentDeal

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! First-child heights, stopping time and delayed verification in Lemma 14.1.
Heights are integers. A delayed target may be an arbitrary real number,
in particular a power g^(1-d) as in Lemma 13.1. -/

structure Schedule where
  h : ℕ
  start : ℕ
  w : ℕ
  b : ℕ
  cut : ℕ
  pos : 0 < w
  bounded : start ≤ h
  large : 2 * 2^w * (b+1) ≤ cut

namespace Schedule
variable (s : Schedule)

def D := 2^s.w

lemma Dpos : 0 < s.D := by unfold D; positivity

lemma cut_pos : 0 < s.cut := lt_of_lt_of_le (by positivity) s.large

def g : ℕ → ℕ
  | 0 => s.start
  | i+1 => g i / s.D - s.b

lemma step (i : ℕ) : s.D * s.g (i+1) ≤ s.g i := by
  rw [g]
  exact (Nat.mul_le_mul_left s.D (Nat.sub_le ..)).trans (Nat.mul_div_le ..)

lemma decreasing : Antitone s.g := by
  apply antitone_nat_of_succ_le
  intro i
  rw [g]
  exact (Nat.sub_le ..).trans (Nat.div_le_self ..)

lemma estimate (i : ℕ) : 2^(s.w*i) * s.g i ≤ s.h := by
  induction i with
  | zero => simpa [g] using s.bounded
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ (s.step i)).trans ih

lemma zero : s.g s.h = 0 := by
  have h := (Nat.lt_two_pow_self (n:=s.h)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left s.h s.pos))
  by_contra! a
  have p := Nat.mul_le_mul_left (2^(s.w*s.h)) (Nat.one_le_iff_ne_zero.mpr a)
  rw [mul_one] at p
  exact (h.trans_le (p.trans (s.estimate s.h))).false

lemma reaches : ∃ i, s.g i < s.cut := ⟨s.h, s.zero ▸ s.cut_pos⟩

def J := Nat.find s.reaches

lemma stop : s.g s.J < s.cut := Nat.find_spec s.reaches

lemma running {i : ℕ} (hi : i < s.J) : s.cut ≤ s.g i :=
  le_of_not_gt (Nat.find_min s.reaches hi)

lemma last (i : ℕ) : i < s.J ↔ s.cut ≤ s.g i := by
  refine ⟨s.running, fun h => lt_of_not_ge fun e => ?_⟩
  exact s.stop.not_ge (h.trans (s.decreasing e))

theorem length : s.w * (s.J-1) ≤ Nat.log 2 s.h := by
  by_cases l : s.J = 0
  · simp [l]
  have good := s.cut_pos.trans_le (s.running (show s.J - 1 < s.J by omega))
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.le_mul_of_pos_right _ good).trans (s.estimate _)

theorem length' : s.J ≤ 1 + Nat.log 2 s.h / s.w := by
  have p := s.length
  rw [mul_comm, ← Nat.le_div_iff_mul_le s.pos] at p
  omega

lemma half {i : ℕ} (hi : i < s.J) : s.g i ≤ 2 * s.D * s.g (i+1) := by
  have h : 2 * s.D * (s.b+1) ≤ s.g i := s.large.trans (s.running hi)
  have e := Nat.lt_mul_div_succ (s.g i) s.Dpos
  rw [mul_add, mul_one] at e
  rw [g]
  have k := Nat.mul_sub s.D (s.g i/s.D) s.b
  rw [mul_assoc, k]
  rw [mul_assoc, mul_add, mul_one] at h
  omega

structure Delay (i : ℕ) (x : ℝ) where
  l : ℕ
  order : (∃ j, i < j ∧ j ≤ s.J ∧ s.g j = l ∧
    ∀ k, i < k → k < j → x < s.g k) ∨
    ((∀ j, i < j → j ≤ s.J → x < s.g j) ∧ l = ⌊x⌋₊ ∧ l < s.cut)
  upper : (l : ℝ) ≤ x
  lower : x ≤ 2 * (s.D:ℝ) * l

/-- Delay to the first admissible later layer or evaluate below cutoff.
The upper estimate l ≤ x is slightly sharper than the 2x/t allowed. -/
def delay {i : ℕ} (hi : i < s.J) (x : ℝ) (x0 : 2 ≤ x)
    (xl : x < s.g i) : s.Delay i x := by
  let P (j : ℕ) := i < j ∧ j ≤ s.J ∧ (s.g j : ℝ) ≤ x
  by_cases h : ∃ j, P j
  · let j := Nat.find h
    obtain ⟨ij,jJ,gj⟩ : P j := Nat.find_spec h
    have m (k : ℕ) (hk : i < k) (kj : k < j) : x < s.g k :=
      lt_of_not_ge fun a => Nat.find_min h kj ⟨hk,kj.le.trans jJ,a⟩
    refine ⟨s.g j, Or.inl ⟨j,ij,jJ,rfl,m⟩,gj,?_⟩
    have lead : x < s.g (j-1) := by
      by_cases h1 : i = j-1
      · rwa [← h1]
      exact m _ (by omega) (by omega)
    have k := s.half (i:=j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at k
    exact lead.le.trans (by exact_mod_cast k)
  have m (j : ℕ) (ij : i < j) (jJ : j ≤ s.J) : x < s.g j :=
    lt_of_not_ge fun a => h ⟨j,ij,jJ,a⟩
  have p : 0 ≤ x := by linarith
  refine ⟨⌊x⌋₊, Or.inr ⟨m,rfl,((Nat.floor_lt p).mpr (m _ hi le_rfl)).trans s.stop⟩,
    Nat.floor_le p,?_⟩
  have hD : 1 ≤ (s.D:ℝ) := by exact_mod_cast s.Dpos
  have e := Nat.lt_floor_add_one x
  have := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) ⌊x⌋₊)
  linarith

end Schedule
end AtgCheck.StageDescent
