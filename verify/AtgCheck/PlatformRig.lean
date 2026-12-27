import AtgCheck.PlatformCenter

/-! A RAM board chosen from the scale alone. Bucket sizes, rail
ownership, ROM, word width and execution time are fixed before the
stored graph or the program is chosen. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open AtgCheck.TagRoute.Call.Center
open StageDescent StageDescent.Series Filter
open scoped Classical

namespace Rig
variable (b : Budget) (n : ℕ) {k : ℕ}

def per := b.k * b.p n
def rom := 824*per b n + 12 + P b.A n

def raw (v : Fin (b.E n) → Euc.Space k) :
    Board (AtgCheck.TagRoute.Call.Center.frame v) (b.controller n) ((h n)^2) (T n) where
  width := h n + 14
  steps := b.L n
  commands := rom b n
  constants := 0
  rails := 0
  bucket := b.pw n
  large := by omega
  step := Ppos
  nonempty := by unfold rom; omega
  read _ _ := Fin.elim0
  divide := Dispatch.split _ _ (b.tape n)

def base (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) :
    Platform (Euc.Space k) b (fun _ => 0) n where
  frame := AtgCheck.TagRoute.Call.Center.frame v
  axes := opposite v unit
  count := (Fintype.card_fin _).symm
  board := raw b n v
  archive := ⟨Empty,Empty.elim⟩

theorem seats : b.E n ≤ T n * per b n := by rw [Budget.E,per,mul_comm]

variable (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1)

def board := Bank.board (base b n v unit) (seats b n)

structure Ready (b : Budget) (n : ℕ) : Prop where
  aligned : b.Aligned n
  time : 824*per b n + 11 ≤ b.L n
  inputs : (h n)^2 ≤ V n

theorem eventual : ∀ᶠ n in atTop, Ready b n := by
  filter_upwards [b.eventual,before 2,before (b.A+1),eventually_ge_atTop 10] with n a d l big
  have hs : 64*per b n ≤ P b.A n := by
    apply Nat.le_of_mul_le_mul_right _ (Tpos (n:=n))
    rw [Nat.mul_assoc,Nat.mul_comm (P b.A n)]
    exact a.rails
  have hL : P b.A n * 2^10 ≤ b.L n := by
    have := b.basic
    have := b.factor
    unfold Budget.L Series.P
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have c : n*(b.c₀+1) ≤ n*b.A := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_add,Nat.mul_one] at l c
    omega
  refine ⟨a,?_,?_⟩
  · have := Ppos (A:=b.A) (n:=n)
    omega
  rw [←Hpow]
  exact Nat.pow_le_pow_right (by decide) d

variable {b n}
theorem chip (a : Ready b n) : Dispatch.Chip (board b n v unit) := by
  have cap : per b n ≤ P b.A n := by
    apply Nat.le_of_mul_le_mul_right _ (Tpos (n:=n))
    rw [Nat.mul_comm (P b.A n)]
    exact a.aligned.valid.upper
  have up : P b.A n ≤ V n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have room : 2^(h n+14) = V n*16384 := by rw [pow_add]; rfl
  have small : 8*(2*per b n+b.pw n) < P b.A n := by
    simpa [per,mul_assoc] using a.aligned.pins
  have hv := Vpos (n:=n)
  constructor
  · have he : b.B n ≤ T n * P b.A n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left n (Nat.le_add_right _ _)) _))
    have p : (0:ℝ) < T n := Nat.cast_pos.mpr Tpos
    have w : (b.B n:ℝ)/T n ≤ P b.A n :=
      (div_le_iff₀ p).mpr (by rw [mul_comm]; exact_mod_cast he)
    change _ ≤ rom b n
    exact (Nat.floor_le_of_le w).trans (Nat.le_add_left ..)
  · exact le_rfl
  · change rom b n < 2^(h n+14)
    unfold rom
    omega
  · have hw := IslandRam.Contiguous.small (h n+14) (per b n*2 + ((h n)^2 + b.pw n))
    change IslandRam.Contiguous.count (h n+14) (per b n*2 + ((h n)^2 + b.pw n)) + 1 + 7 <
      2^(h n+14)
    have := a.inputs
    omega

end Rig
end AtgCheck.Feedback.Bridge.Platform
