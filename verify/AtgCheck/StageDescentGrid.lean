import AtgCheck.RailSums

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! The two scalar errors and precision window in §14. -/
variable {p q p' q' : ℕ} {x y u v : ℝ}

/-- x−y is a multiple of 2^p plus an error of size at most 2^(−q). -/
def Close (p q : ℕ) (x y : ℝ) :=
  ∃ g : ℝ, Grid 2 p g ∧ ‖x-y-g‖ ≤ ((2:ℝ)^q)⁻¹

namespace Close

lemma exact (p q : ℕ) (x : ℝ) : Close p q x x := ⟨0,Grid.zero,by simp⟩

theorem weaken (h : Close p q x y) (a : p' ≤ p) (b : q' ≤ q) :
    Close p' q' x y := by
  obtain ⟨g,hg,le⟩ := h
  exact ⟨g,hg.weaken Rail.radix (by omega), le.trans
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) b))⟩

theorem symm (h : Close p q x y) : Close p q y x := by
  obtain ⟨g,hg,le⟩ := h
  refine ⟨-g,hg.neg,?_⟩
  rwa [show y-x- -g = -(x-y-g) by ring,norm_neg]

theorem shift (h : Close p q x y) (j : ℤ)
    (a : (p':ℤ) ≤ p+j) (b : (q':ℤ)+j ≤ q) :
    Close p' q' ((2:ℝ)^j*x) ((2:ℝ)^j*y) := by
  obtain ⟨g,hg,le⟩ := h
  have z : Grid 2 j ((2:ℝ)^j) := by simpa using (Grid.zpow (K:=ℝ) (d:=2) (a:=j))
  refine ⟨(2:ℝ)^j*g,(z.mul hg Rail.radix).weaken Rail.radix (by omega),?_⟩
  rw [← mul_sub,← mul_sub,norm_mul,norm_zpow,show ‖(2:ℝ)‖=2 by norm_num]
  apply (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^j)).trans
  rw [← zpow_natCast (2:ℝ) q,← zpow_natCast (2:ℝ) q',← zpow_neg,← zpow_neg,
    ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem total {I : Type} [Fintype I] {a : ℕ} {X Y : I → ℝ}
    (card : Fintype.card I ≤ 2^a) (h : ∀ i, Close p (a+q) (X i) (Y i)) :
    Close p q (∑ i, X i) (∑ i, Y i) := by
  choose g hg le using h
  refine ⟨∑ i, g i,Grid.sum (fun i _ => hg i),?_⟩
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact Rail.norm_budget card le

theorem triangle (h : Close p (q+1) x y) (k : Close p (q+1) y v) :
    Close p q x v := by
  obtain ⟨g,hg,le⟩ := h
  obtain ⟨f,hf,lt⟩ := k
  refine ⟨g+f,hg.add hf,?_⟩
  rw [show x-v-(g+f) = (x-y-g)+(y-v-f) by ring]
  apply (norm_add_le _ _).trans ((add_le_add le lt).trans ?_)
  rw [pow_succ,mul_inv]
  exact le_of_eq (by ring)

theorem right (h : Close p q x y) (z : ℝ) : Close p q (x+z) (y+z) := by
  simpa [Close] using h

end Close

structure Window where
  E : ℕ
  W : ℕ
  U : ℕ
  C : ℕ
  c : ℕ
  pos : 0 < E
  floor : E ≤ W
  volume : W ≤ U
  precision : C + 5000 < c

namespace Window
variable (w : Window) {j : ℤ}

def high := 2048*w.E
def bits := w.C*w.W
def low := -(w.high:ℤ) - ↑((w.C+2)*w.W)
def retain (j : ℤ) := w.low ≤ j ∧ j < (w.high:ℤ)

lemma space : w.bits + 2*w.W + 2*w.high ≤ w.c*w.U := by
  have m := Nat.mul_le_mul_right w.W w.precision.le
  rw [Nat.add_mul] at m
  unfold bits high
  have := w.floor
  have := Nat.mul_le_mul_left w.c w.volume
  omega

lemma keep (h : w.retain j) : (w.high:ℤ) ≤ ↑(w.c*w.U) + j ∧
    (↑(w.bits+w.high):ℤ) + j ≤ ↑(w.c*w.U) := by
  have a := w.space
  unfold retain low at h
  rw [Nat.add_mul] at h
  unfold bits at *
  omega

lemma ceiling (h : j < w.low) : j ≤ -(↑(w.bits+w.high):ℤ) := by
  unfold low at h
  rw [Nat.add_mul] at h
  unfold bits
  omega

/-- Precision per path. Outside the window the old signed path is
discarded completely, before the new decomposition is substituted. -/
theorem local_error (original : Grid 2 0 x) (unit : ‖x‖ ≤ 1)
    (step : Close (w.c*w.U) (w.c*w.U) x y) (j : ℤ) :
    Close w.high (w.bits+w.high) ((2:ℝ)^j*x)
      (if w.retain j then (2:ℝ)^j*y else 0) := by
  split
  next h => exact step.shift j (w.keep h).1 (w.keep h).2
  next h =>
    by_cases a : (w.high:ℤ) ≤ j
    · have z : Grid 2 j ((2:ℝ)^j) := by simpa using (Grid.zpow (K:=ℝ) (d:=2) (a:=j))
      exact ⟨_,(z.mul original Rail.radix).weaken Rail.radix (by omega),by simp⟩
    have l : j < w.low := lt_of_not_ge fun b => h ⟨b,lt_of_not_ge a⟩
    refine ⟨0,Grid.zero,?_⟩
    rw [sub_zero,sub_zero,norm_mul,norm_zpow,show ‖(2:ℝ)‖=2 by norm_num]
    apply (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^j) unit).trans
    rw [← zpow_natCast,← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (w.ceiling l)

end Window
end AtgCheck.StageDescent
