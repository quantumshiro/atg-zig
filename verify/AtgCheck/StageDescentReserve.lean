import AtgCheck.StageDescentHeights

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! The side length is chosen before inspecting a descriptor. Cells
pick distinct rails from *other* cells on the same line. This selection
is injective per cell. Different cells can use a common rail in series. -/

namespace Reserve

def bits (k C W E : ℕ) := Nat.clog 2 (2*k*C*W/E + 2)
def side (k C W E : ℕ) := 2^bits k C W E
def factor (k C : ℕ) := 4*k*C+4

variable {k C W E : ℕ}

lemma pos : 0 < side k C W E := by unfold side; positivity

lemma lower (h : 0 < E) : 2*k*C*W ≤ (side k C W E - 1)*E := by
  have b : 2*k*C*W/E+2 ≤ side k C W E := Nat.le_pow_clog (by decide) _
  have h1 : 2*k*C*W/E + 1 ≤ side k C W E - 1 := by omega
  exact (Nat.lt_mul_div_succ _ h).le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right E h1)

lemma upper (h : E ≤ W) : side k C W E * E ≤ factor k C * W := by
  have hp : 1 < 2*k*C*W/E+2 := lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left ..)
  have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
  have h0 := Nat.clog_pos (by decide : 1 < 2) hp
  have h1 : side k C W E ≤ 2*(2*k*C*W/E+2) := by
    apply le_trans _ (Nat.mul_le_mul_left 2 lt.le)
    unfold side bits
    rw [← pow_succ']
    exact (congrArg (fun j => (2:ℕ)^j) (Nat.succ_pred_eq_of_pos h0)).ge
  unfold factor
  nlinarith only [Nat.mul_le_mul_right E h1,Nat.div_mul_le_self (2*k*C*W) E,h]

theorem slots {r m R N per : ℕ} (hk : 0 < k) (hr : 0 < r) (he : 0 < E)
    (rails : E = k*r*per) (vol : r*m*R ≤ 2*W) (cat : N ≤ C*R) :
    m*N ≤ (side k C W E-1)*per := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hk hr)
  calc
    _ ≤ k*r*(m*(C*R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cat)
    _ = k*C*(r*m*R) := by ring
    _ ≤ k*C*(2*W) := Nat.mul_le_mul_left _ vol
    _ = 2*k*C*W := by ring
    _ ≤ (side k C W E-1)*E := lower he
    _ = _ := by rw [rails]; ring

theorem assign {q per n : ℕ} (cell : Fin q) (h : n ≤ (q-1)*per) :
    ∃ a : Fin n ↪ Fin q × Fin per, ∀ i, (a i).1 ≠ cell := by
  cases q with
  | zero => exact Fin.elim0 cell
  | succ q =>
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card (Fin q × Fin per) by simpa using h)
    exact ⟨a.trans (cell.succAboveEmb.prodMap (Function.Embedding.refl _)),
      fun i => Fin.succAbove_ne _ _⟩

def rate (M : ℝ) (k C : ℕ) := 1 / (2*M*factor k C)

lemma rate_pos {M : ℝ} (hm : 0 < M) : 0 < rate M k C := by
  unfold rate factor
  positivity

def geometry (k C : ℕ) (M : ℝ) (hm : 0 < M) : Geometry where
  C := 9*k
  η := rate M k C
  L₀ := 3+4*(9*k)/rate M k C
  pos := rate_pos hm
  nonneg := by positivity
  large := by
    have := rate_pos (k:=k) (C:=C) hm
    exact le_add_of_nonneg_right (by positivity)
  margin := by
    have := rate_pos (k:=k) (C:=C) hm
    rw [mul_add, mul_div_cancel₀ _ this.ne']
    linarith

lemma saving {U : ℕ} {M : ℝ} (hm : 0 < M) (hw : E ≤ W) (hu : W ≤ U) :
    (geometry k C M hm).η * side k C W E * E ≤ U/(2*M) := by
  have f : (0:ℝ) < factor k C := by unfold factor; positivity
  have h : (side k C W E:ℝ)*E ≤ (factor k C:ℝ)*U := by
    exact_mod_cast (upper (k:=k) (C:=C) hw).trans (Nat.mul_le_mul_left _ hu)
  simp only [geometry,rate]
  field_simp
  linarith

end Reserve
end AtgCheck.StageDescent
