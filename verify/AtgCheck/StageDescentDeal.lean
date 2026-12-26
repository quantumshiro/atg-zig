import AtgCheck.StageDescentSplice

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Cyclic dealing in Lemma 14.1. The common cell size uses integer ceiling
division, so the one-block rounding loss matters even in a small instance. -/

namespace Deal

variable {N : ℕ}

def order (f : Fin N → ℕ) : Equiv.Perm (Fin N) :=
  Tuple.sort (fun i => OrderDual.toDual (f i))

theorem stable (f : Fin N → ℕ) {i j : Fin N} (hij : i < j)
    (he : f (order f i) = f (order f j)) : order f i < order f j :=
  ((Tuple.eq_sort_iff (f := fun i => OrderDual.toDual (f i))).mp rfl).2 i j hij
    (congrArg OrderDual.toDual he)

def desc (f : Fin N → ℕ) (i : ℕ) : ℕ :=
  if h : i < N then f (order f ⟨i,h⟩) else 0

theorem sorted (f : Fin N → ℕ) : Antitone (desc f) := by
  intro i j hij
  by_cases h : j < N
  · have ih : i < N := lt_of_le_of_lt hij h
    rw [desc, desc, dif_pos ih, dif_pos h]
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (f i))
      (show (⟨i,ih⟩ : Fin N) ≤ ⟨j,h⟩ from hij)
  · rw [desc, dif_neg h]
    exact Nat.zero_le _

theorem mass (f : Fin N → ℕ) : ∑ i ∈ range N, desc f i = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (order f) f]
  exact sum_congr rfl fun i _ => by simp [desc]

def load (f : ℕ → ℕ) (d r a : ℕ) := ∑ j ∈ range d, f (j*r+a)

theorem total (f : ℕ → ℕ) (r d : ℕ) :
    ∑ a ∈ range r, load f d r a = ∑ i ∈ range (d*r), f i := by
  induction d with
  | zero => simp [load]
  | succ d ih =>
    simp only [load, sum_range_succ, sum_add_distrib, Nat.succ_mul, sum_range_add] at *
    exact congrArg (· + ∑ a ∈ range r, f (d*r+a)) ih

theorem difference {f : ℕ → ℕ} (h : Antitone f) (d r a : ℕ) {b : ℕ} (hb : b < r) :
    load f d r a ≤ load f d r b + f 0 := by
  cases d with
  | zero => simp [load]
  | succ d =>
    unfold load
    rw [sum_range_succ', sum_range_succ]
    have ht : ∑ j ∈ range d, f ((j+1)*r+a) ≤ ∑ j ∈ range d, f (j*r+b) := by
      apply sum_le_sum
      intro j _
      apply h
      rw [Nat.succ_mul]
      omega
    have h0 := h (show 0 ≤ 0*r+a from Nat.zero_le _)
    omega

theorem above_average {d r : ℕ} (f : Fin (d*r) → ℕ) (a : ℕ) :
    r * load (desc f) d r a ≤ ∑ i, f i + r * desc f 0 := by
  have h := sum_le_sum (s := range r) fun b hb =>
    difference (sorted f) d r a (mem_range.mp hb)
  simpa only [sum_const, card_range, smul_eq_mul, sum_add_distrib, total, mass] using h

/-- All volumes refer to the same call size R. C is a structural constant,
d blocks are merged into each of r cells, and each block has cap slots. -/
structure Distribution where
  d : ℕ
  r : ℕ
  C : ℕ
  R : ℕ
  W : ℕ
  cap : ℕ
  f : Fin (d*r) → ℕ
  hd : 0 < d
  hr : 0 < r
  hR : 0 < R
  blocks : 16*C ≤ d
  room : r*R ≤ W
  physical : cap*R*(r*d) ≤ C*W
  enabled : 16*(∑ i, f i)*R ≤ W
  valid : ∀ i, f i ≤ cap

namespace Distribution

variable (s : Distribution)

def m := (s.W - 1) / (s.r*s.R) + 1

def U := s.r * s.m * s.R

def count (a : Fin s.r) := load (desc s.f) s.d s.r a

theorem volume : s.W ≤ s.U ∧ s.U ≤ 2*s.W := by
  have hp := Nat.mul_pos s.hr s.hR
  have h := Nat.lt_mul_div_succ (s.W-1) hp
  have h' := Nat.mul_div_le (s.W-1) (s.r*s.R)
  rw [show s.U = s.r*s.R*((s.W-1)/(s.r*s.R)+1) by unfold U m; ring]
  rw [Nat.mul_succ] at h ⊢
  have := s.room
  omega

theorem slots : s.cap * s.d ≤ s.C * s.m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos s.hr s.hR)
  have h := le_trans s.physical (Nat.mul_le_mul_left s.C s.volume.1)
  unfold U at h
  nlinarith only [h]

theorem capacity (a : Fin s.r) : 8 * s.count a ≤ s.m := by
  have hp : desc s.f 0 ≤ s.cap := by
    unfold desc
    split
    · exact s.valid _
    · exact Nat.zero_le _
  have hl := above_average s.f a.val
  have hblocks := Nat.mul_le_mul_left s.cap s.blocks
  have hpos := Nat.mul_pos s.hr s.hR
  have hsmall : 16*s.cap ≤ s.m := by
    by_cases hC : 0 < s.C
    · apply Nat.le_of_mul_le_mul_left _ hC
      nlinarith only [s.slots, hblocks]
    · have hz := s.slots
      rw [show s.C = 0 by omega, zero_mul] at hz
      have := Nat.le_of_mul_le_mul_right (b := 0) (by simpa using hz : s.cap*s.d ≤ 0*s.d) s.hd
      omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  unfold count
  have h1 := Nat.mul_le_mul_right (16*s.R) hl
  have h2 := Nat.mul_le_mul_left (16*s.r*s.R) hp
  have h3 := Nat.mul_le_mul_left (s.r*s.R) hsmall
  have h4 := le_trans s.enabled s.volume.1
  unfold U at h4
  nlinarith only [h1,h2,h3,h4]

end Distribution
end Deal
end AtgCheck.StageDescent
