import AtgCheck.TileGrid
import AtgCheck.CheckCount

/-! A surface scale n supports R*n tiles, with a fixed load constant
independent of both the side R and the number of parallel copies. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

lemma shell (R : ℕ) (hR : 0 < R) (m : ℕ) :
    (R+1)^(m+1) ≤ R^(m+1) + 2^(m+1)*R^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (R+1)^(m+1) ≤ 2^(m+1)*R^(m+1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    calc
      _ = (R+1)^(m+1)*R+(R+1)^(m+1) := by rw [pow_succ _ (m+1),mul_add,mul_one]
      _ ≤ (R^(m+1) + 2^(m+1)*R^m)*R + 2^(m+1)*R^(m+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right R ih) h
      _ = _ := by ring

namespace GridBox
variable (b : Bundle E) (R : ℕ)

def area := R^(Fintype.card (Port b))
def scale (r : ℕ) := area b R * r
def load := (2:ℝ)^(Fintype.card (Port b)+1)*bits b.Index

lemma load_pos : 0 ≤ load b := mul_nonneg (by positivity) (bits_nonneg _)

lemma surface (hr : 0 < R) :
    Fintype.card (Width b R) ≤ 2^(Fintype.card (Port b)+1)*area b R := by
  unfold Width
  rw [Fintype.card_fin,card_checks,card_centers,← pow_succ,← pow_succ]
  exact Nat.sub_le_iff_le_add'.mpr (shell R hr _)

lemma exterior (hr : 0 < R) (r : ℕ) :
    ∑ i : Leg b (Width b R) r, bits (Alpha b (Width b R) r i) ≤ load b * scale b R r := by
  rw [← bits_pi]
  change bits (Outside b (Width b R) r) ≤ _
  rw [bits_out]
  have h := Nat.cast_le (α := ℝ) |>.mpr (surface b R hr)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))
    (bits_nonneg _)).trans_eq ?_
  unfold load scale
  push_cast
  ring

lemma volume (r) : Fintype.card (Centers b R)*r = R*scale b R r := by
  rw [card_centers,scale,area]
  ring

lemma large (hr : 0 < R) (r) : r ≤ scale b R r :=
  Nat.le_mul_of_pos_left _ (pow_pos hr _)

end GridBox
end AtgCheck.Volume
