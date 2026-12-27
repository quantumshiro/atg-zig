import AtgCheck.TagRouteWindow

/-! Power-of-two record packs of size Θ(g^(10d)). For any fixed word multiplier they fit in a delayed word, including all keys, positions and marker fields. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Scale
open StageDescent.Series
variable {κ d t v A B : ℝ} {g w r j b m h G : ℕ}

def block (l : ℕ) := 2^(l-1)
def radix (l : ℕ) := 2^(l/3)
def packet (d : ℝ) (g : ℕ) := 2^Nat.clog 2 ⌈(g:ℝ)^(10*d)⌉₊
def passes (K g l : ℕ) := Packing.slots (K*g) (l/3)

lemma block_pos (l : ℕ) : 0 < block l := by unfold block;positivity
lemma packet_pos (d : ℝ) (g : ℕ) : 0 < packet d g := by unfold packet;positivity
lemma radix_pos (l : ℕ) : 0 < radix l := by unfold radix;positivity

lemma packet_lower (d : ℝ) (g : ℕ) : (g:ℝ)^(10*d) ≤ packet d g :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1<2) _))

lemma packet_upper (p : 0 < d) :
    ∀ᶠ g : ℕ in atTop, (packet d g:ℝ) ≤ 4*(g:ℝ)^(10*d) := by
  filter_upwards [eventually (by positivity : 0 < 10*d) 16] with g a
  have h : (2:ℕ)^4 ≤ ⌈(g:ℝ)^(10*d)⌉₊ := by
    norm_num
    exact_mod_cast a.trans (Nat.le_ceil _)
  have r := Nat.cast_lt (α:=ℝ) |>.mpr (Column.pad_size le_rfl h).2
  push_cast at r
  have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ (g:ℝ)^(10*d))
  unfold packet
  push_cast
  linarith only [r,a,b]

namespace Valid
variable (e : Valid κ d t)
include e

theorem fits (A : ℝ) (u : 0 ≤ A) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l →
      (packet d g:ℝ)*(A*g) ≤ width κ l := by
  have pos := e.scale
  have z := e.exponent
  filter_upwards [separate e.pack (4*A) (by positivity : 0 < (t/2)^(1+κ)),
    packet_upper e.positive,eventually_gt_atTop 0] with g h p g₀ l w
  have m := Real.rpow_le_rpow (by positivity) w.1 (by positivity : 0 ≤ 1+κ)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    mul_comm (1-d)] at m
  rw [Real.rpow_add (by positivity),Real.rpow_one] at h
  exact (show (packet d g:ℝ)*(A*g) ≤ (l:ℝ)^(1+κ) by
    linarith only [m,h,mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ A*g)]).trans (Nat.le_ceil _)

end Valid
end Scale

end AtgCheck.TagRoute
